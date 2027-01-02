module

public import TopComb.Hamiltonicity.Cubes
public import TopComb.Polytopes.SimplexFaces
public import TopComb.Shelling.PerfectMatchings

/-!
# Hamilton cycles in cover graphs of shellable face posets

Let `L` be a finite poset with a least and a greatest element in which the intervals are Eulerian,
for instance the face lattice of a polytope. Let `F 1, …, F N` be a shelling of the boundary
`L ∖ {⊤}` such that the intervals below `F i`, `i < N`, are boolean. Then the cover graph of `L` has
a Hamilton cycle in which the two neighbors of `⊤` are `F 1` and `F N`. For boundaries of simplicial
polytopes this is a theorem of R. Lauff.

The elements of `F i` that are not in an earlier cell form a boolean interval `[R i, F i]`, which
is a cube of positive dimension for `i < N`, and the last block is `{F N, ⊤}`. The reversed list
is a shelling as well, and its perfect matching connects the blocks: it pairs `F i`, `i > 1`, with
an element that is covered by `F i` and that lies in an earlier cell. By the theorem of P. Gregor
the matching can be completed to a Hamilton cycle by edges inside the blocks.

## Main results

* `TopComb.CellShelling.isSplittable_newFaces`: the blocks are splittable.
* `TopComb.CellShelling.IsShelling.exists_isHamiltonianCycle`: **the Hamilton cycle.**

## References

* R. Lauff, *The face lattice of any simplicial polytope is Hamiltonian*, arXiv:2609.19938.
-/

@[expose] public section

open Set SimpleGraph TopComb.Polytopes TopComb.Hamiltonicity

namespace TopComb.CellShelling

variable {P : Type*} [PartialOrder P] [Finite P] {l u v : List P} {a b x : P} {ρ : P → ℕ}

omit [Finite P] in
/-- **New faces form cubes.** Let the interval below `a` be boolean, and let `m` be a proper part of
the set of the elements covered by `a`. The elements below `a` that are not below an element of `m`
form an interval of positive length of the boolean lattice, which is splittable in the cover
graph. -/
theorem isSplittable_newFaces [DecidableEq P] (ha : IsBooleanPoset (Iic a)) {m : Set P}
    (hm : ∀ z ∈ m, z ⋖ a) {z₀ : P} (hz₀ : z₀ ⋖ a) (hz₀m : z₀ ∉ m) {S : Finset P}
    (hS : ∀ c, c ∈ S ↔ c ≤ a ∧ ∀ z ∈ m, ¬ c ≤ z) : IsSplittable (hasse P) S := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := ha
  -- the boolean lattice of the finite subsets of `Fin k`
  let g : Finset (Fin k) → P := fun T => (e.symm (T : Set (Fin k))).1
  have hg : ∀ T T', g T ≤ g T' ↔ T ⊆ T' := fun T T' => by
    rw [← Finset.coe_subset]
    exact e.symm.le_iff_le
  have hga : ∀ T, g T ≤ a := fun T => (e.symm (T : Set (Fin k))).2
  have hsurj : ∀ c, c ≤ a → ∃ T, g T = c := fun c hc => by
    refine ⟨(e ⟨c, hc⟩).toFinset, ?_⟩
    simp [g]
  have htop : g Finset.univ = a := by
    obtain ⟨T, hT⟩ := hsurj a le_rfl
    exact (hga _).antisymm (hT ▸ (hg _ _).2 (Finset.subset_univ T))
  have hinj : Function.Injective g := fun T T' h =>
    Finset.Subset.antisymm ((hg _ _).1 h.le) ((hg _ _).1 h.ge)
  have hcov : ∀ T T', T ⋖ T' → g T ⋖ g T' := fun T T' h => by
    refine ⟨lt_of_le_of_ne ((hg _ _).2 h.le) fun h' => h.ne (hinj h'), fun c h1 h2 => ?_⟩
    obtain ⟨T'', rfl⟩ := hsurj c (h2.le.trans (hga _))
    exact h.2 (lt_of_le_of_ne ((hg _ _).1 h1.le) fun h' => h1.ne (h' ▸ rfl))
      (lt_of_le_of_ne ((hg _ _).1 h2.le) fun h' => h2.ne (h' ▸ rfl))
  -- the elements covered by `a` are the complements of the points
  have hcoatom : ∀ z, z ⋖ a → ∃ i, g (Finset.univ.erase i) = z := fun z hz => by
    obtain ⟨T, rfl⟩ := hsurj z hz.le
    have hT : T ≠ Finset.univ := fun h => hz.ne (by rw [h, htop])
    obtain ⟨i, hi⟩ : ∃ i, i ∉ T := by
      by_contra! h
      exact hT (Finset.eq_univ_of_forall h)
    have h1 : T ⊆ Finset.univ.erase i := Finset.subset_erase.2 ⟨Finset.subset_univ _, hi⟩
    have h2 : g (Finset.univ.erase i) ≠ a := fun h => by
      have := hinj (h.trans htop.symm)
      exact absurd (this ▸ Finset.mem_univ i) (Finset.notMem_erase i _)
    exact ⟨i, (hz.eq_or_eq ((hg _ _).2 h1) (hga _)).resolve_right h2⟩
  let R : Finset (Fin k) := Finset.univ.filter fun i => g (Finset.univ.erase i) ∈ m
  have hR : ∀ T, (∀ z ∈ m, ¬ g T ≤ z) ↔ R ⊆ T := fun T => by
    constructor
    · intro h i hi
      by_contra hiT
      exact h _ (Finset.mem_filter.1 hi).2
        ((hg _ _).2 (Finset.subset_erase.2 ⟨Finset.subset_univ _, hiT⟩))
    · intro h z hz hTz
      obtain ⟨i, rfl⟩ := hcoatom z (hm z hz)
      exact Finset.notMem_erase i _
        ((hg _ _).1 hTz (h (Finset.mem_filter.2 ⟨Finset.mem_univ i, hz⟩)))
  have hlt : R ⊂ Finset.univ := by
    obtain ⟨i, hi⟩ := hcoatom z₀ hz₀
    refine Finset.ssubset_univ_iff.2 fun h => hz₀m ?_
    rw [← hi]
    have hi' : i ∈ R := by rw [h]; exact Finset.mem_univ i
    exact (Finset.mem_filter.1 hi').2
  have h := (isSplittable_Icc hlt).map (H := hasse P) ⟨g, hinj⟩ fun T _ T' _ h =>
    hasse_adj.2 ((hasse_adj.1 h).imp (hcov T T') (hcov T' T))
  convert h using 1
  ext c
  rw [hS, Finset.mem_map]
  constructor
  · rintro ⟨hca, hc⟩
    obtain ⟨T, rfl⟩ := hsurj c hca
    exact ⟨T, Finset.mem_Icc.2 ⟨(hR T).1 hc, Finset.subset_univ T⟩, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨hga T, (hR T).2 (Finset.mem_Icc.1 hT).1⟩

/-- A perfect matching of a graph from perfect matchings of the fibers of a function. -/
theorem exists_matching_of_fibers {V ι : Type*} {G : SimpleGraph V} (f : V → ι)
    (h : ∀ v, IsMatched G (f ⁻¹' {f v})) : ∃ σ : V → V, Function.Involutive σ ∧
      (∀ v, G.Adj v (σ v)) ∧ ∀ v, f (σ v) = f v := by
  have h' : ∀ i, ∃ τ : V → V, Function.Involutive τ ∧
      ∀ v, f v = i → G.Adj v (τ v) ∧ f (τ v) = i := fun i => by
    by_cases hi : ∃ v, f v = i
    · obtain ⟨v, rfl⟩ := hi
      obtain ⟨τ, h1, h2, -⟩ := h v
      exact ⟨τ, h1, h2⟩
    · exact ⟨id, fun _ => rfl, fun v hv => absurd ⟨v, hv⟩ hi⟩
  choose τ hτ hadj using h'
  exact ⟨fun v => τ (f v) v, fun v => by
    change τ (f (τ (f v) v)) (τ (f v) v) = v
    rw [(hadj _ v rfl).2, hτ], fun v => (hadj _ v rfl).1, fun v => (hadj _ v rfl).2⟩

/-- **The first cell of a shelling that contains a given element.** For a shelling `w ++ [d]` of
`P ∖ {⊤}` there is a function `f` with values in the list such that `f c = a` for a cell `a ≠ d` if
and only if `a` is the first cell with `c ≤ a`, and `f c = d` if and only if `c = d` or `c = ⊤`. -/
theorem IsShelling.exists_firstCell [OrderTop P] (hρ : IsEulerianRank ρ) {w : List P} {d : P}
    (h : IsShelling (Iio (⊤ : P)) (w ++ [d])) : ∃ f : P → P, (∀ c, f c ∈ w ++ [d]) ∧
      (∀ u a v, w ++ [d] = u ++ a :: v → v ≠ [] → ∀ c, f c = a ↔ c ≤ a ∧ ∀ b ∈ u, ¬ c ≤ b) ∧
      (∀ c, f c = d ↔ c = d ∨ c = ⊤) ∧ ∀ u v, w ++ [d] = u ++ v → ∀ b ∈ u, ∀ c ≤ b, f c ∈ u := by
  classical
  have hdw : d ∉ w := fun hd =>
    (List.nodup_append.1 h.nodup).2.2 d hd d (List.mem_singleton_self d) rfl
  have hlast := h.newFaces_last hρ
  have hspec : ∀ c, (∃ u a v, w = u ++ a :: v ∧ (w.find? (c ≤ ·)).getD d = a ∧ c ≤ a ∧
      ∀ b ∈ u, ¬ c ≤ b) ∨ ((w.find? (c ≤ ·)).getD d = d ∧ ∀ b ∈ w, ¬ c ≤ b) := fun c => by
    cases hc : w.find? (c ≤ ·) with
    | none => exact .inr ⟨rfl, fun b hb => by simpa using List.find?_eq_none.1 hc b hb⟩
    | some a =>
      obtain ⟨h1, u, v, h2, h3⟩ := List.find?_eq_some_iff_append.1 hc
      exact .inl ⟨u, a, v, h2, rfl, by simpa using h1, fun b hb => by simpa using h3 b hb⟩
  have huniq : ∀ {u v u' v' : List P} {a : P}, w ++ [d] = u ++ a :: v → w ++ [d] = u' ++ a :: v' →
      u = u' := fun {u v u' v' a} h1 h2 => by
    have hn := h.nodup
    rw [h1, List.nodup_append, List.nodup_cons] at hn
    have h3 : a ∉ u := fun ha => hn.2.2 a ha a List.mem_cons_self rfl
    exact ((List.append_cons_inj_of_notMem h3 hn.2.1.1).1 (h1.symm.trans h2)).1
  refine ⟨fun c => (w.find? (c ≤ ·)).getD d, fun c => ?_, fun u a v hl hv c => ?_, fun c => ?_,
    fun u v hl b hb c hcb => ?_⟩
  · rcases hspec c with ⟨u, a, v, h1, h2, -⟩ | ⟨h1, -⟩
    · change (w.find? (c ≤ ·)).getD d ∈ _
      rw [h2, h1]
      simp
    · simp only [h1]
      simp
  · have had : a ≠ d := by
      rintro rfl
      have h1 := huniq (v := []) (u := w) rfl hl
      rw [h1] at hl
      exact hv (List.cons.inj (List.append_cancel_left hl)).2.symm
    rcases hspec c with ⟨u', a', v', h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · simp only [h2]
      have h5 : w ++ [d] = u' ++ a' :: (v' ++ [d]) := by simp [h1]
      constructor
      · rintro rfl
        exact huniq hl h5 ▸ ⟨h3, h4⟩
      · rintro ⟨h6, h7⟩
        by_contra hne
        rcases List.append_eq_append_iff.1 (hl.symm.trans h5) with ⟨m, h8, h9⟩ | ⟨m, h8, h9⟩
        · cases m with
          | nil => exact hne (List.cons.inj h9).1.symm
          | cons e m =>
            have := (List.cons.inj h9).1
            exact h4 a (by simp [h8, this]) h6
        · cases m with
          | nil => exact hne (List.cons.inj h9).1
          | cons e m =>
            have := (List.cons.inj h9).1
            exact h7 a' (by simp [h8, this]) h3
    · simp only [h1]
      refine iff_of_false had.symm fun ⟨h3, _⟩ => h2 a ?_ h3
      have ha : a ∈ w ++ [d] := by simp [hl]
      simpa [had] using ha
  · rcases hspec c with ⟨u', a', v', h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · simp only [h2]
      have ha' : a' ∈ w := by simp [h1]
      refine iff_of_false (fun h => hdw (h ▸ ha')) ?_
      rintro (rfl | rfl)
      · exact h.not_le ha' h3
      · exact (h.mem_iff_covBy.1 (List.mem_append_left _ ha')).lt.not_ge h3
    · simp only [h1, true_iff]
      by_contra! hne
      obtain ⟨b, hcb, hb⟩ := exists_le_covBy_of_finite (lt_top_iff_ne_top.2 hne.2)
      have hbl := h.mem_iff_covBy.2 hb
      rw [List.mem_append, List.mem_singleton] at hbl
      rcases hbl with hbl | rfl
      · exact h2 b hbl hcb
      · exact hne.1 (hlast.le ⟨hcb, fun ⟨b, hb, h⟩ => h2 b hb h⟩)
  · rcases hspec c with ⟨u', a', v', h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · simp only [h2]
      have h5 : w ++ [d] = u' ++ a' :: (v' ++ [d]) := by simp [h1]
      rcases List.append_eq_append_iff.1 (hl.symm.trans h5) with ⟨m, h8, h9⟩ | ⟨m, h8, h9⟩
      · exact absurd hcb (h4 b (by simp [h8, hb]))
      · cases m with
        | nil => exact absurd hcb (h4 b (by simpa [h8] using hb))
        | cons e m =>
          have := (List.cons.inj h9).1
          simp [h8, this]
    · simp only [h1]
      have hbl : b ∈ w ++ [d] := by simp [hl, hb]
      rw [List.mem_append, List.mem_singleton] at hbl
      rcases hbl with hbl | rfl
      · exact absurd hcb (h2 b hbl)
      · exact hb

/-- **Hamilton cycles along shellings.** Let `P` be a finite poset with a least and a greatest
element and an Eulerian rank, for instance the face lattice of a polytope, and let `F, …, G` be a
shelling of `P ∖ {⊤}` with at least two cells. If the interval below every cell except possibly `G`
is boolean, then the cover graph of `P` has a Hamilton cycle in which the two neighbors of `⊤` are
`F` and `G`. -/
theorem IsShelling.exists_isHamiltonianCycle [DecidableEq P] [BoundedOrder P]
    (hρ : IsEulerianRank ρ) {m : List P} {F G : P} (h : IsShelling (Iio (⊤ : P)) (F :: m ++ [G]))
    (hbool : ∀ a ∈ F :: m, IsBooleanPoset (Iic a)) :
    ∃ p : (hasse P).Walk ⊤ ⊤, p.IsHamiltonianCycle ∧ p.snd = F ∧ p.penultimate = G := by
  classical
  have := Fintype.ofFinite P
  have hlt : ∀ a ∈ F :: m ++ [G], a ⋖ ⊤ := fun a ha => h.mem_iff_covBy.1 ha
  have hGF : G ∉ F :: m := fun hG =>
    (List.nodup_append.1 h.nodup).2.2 G hG G (List.mem_singleton_self G) rfl
  have hG := hlt G (by simp)
  have hF := hlt F (by simp)
  -- the perfect matching of the reversed shelling
  have h' : IsShelling (Iio (⊤ : P)) (G :: m.reverse ++ [F]) := by simpa using h.reverse hρ
  obtain ⟨f', hf'l, hf'1, hf'2, -⟩ := h'.exists_firstCell hρ
  obtain ⟨σ, hσ, hσadj, hσf⟩ := exists_matching_of_fibers (G := hasse P) f' fun c => by
    obtain ⟨u, v, hl⟩ := List.append_of_mem (hf'l c)
    by_cases hv : v = []
    · have hFc : f' c = F := by
        subst hv
        exact (List.cons.inj (List.append_inj' hl rfl).2).1.symm
      rw [hFc]
      have h1 : f' ⁻¹' {F} = {F, ⊤} := Set.ext hf'2
      exact h1 ▸ isMatched_pair (hasse_adj.2 (.inl hF))
    · have h1 : f' ⁻¹' {f' c} = Iic (f' c) \ {c | ∃ b ∈ u, c ≤ b} := Set.ext fun e => by
        refine (hf'1 u _ v hl hv e).trans (and_congr_right fun _ => ?_)
        simp
      exact h1 ▸ h'.isMatched_newFaces hρ hl hv
  have hσtop : σ ⊤ = F := by
    have h1 : f' (σ ⊤) = F := (hσf ⊤).trans ((hf'2 ⊤).2 (.inr rfl))
    exact ((hf'2 _).1 h1).resolve_right (hσadj ⊤).ne'
  -- the partner of a cell `a ≠ F` is covered by `a` and lies in an earlier cell
  have hσcell : ∀ u a v, F :: m ++ [G] = u ++ a :: v → u ≠ [] → ∃ b ∈ u, σ a ≤ b := by
    intro u a v hl hu
    have hl' : G :: m.reverse ++ [F] = v.reverse ++ a :: u.reverse := by
      have := congrArg List.reverse hl
      simpa using this
    have hspec := hf'1 _ a _ hl' (by simpa using hu)
    have hanot : ∀ b ∈ v.reverse, ¬ a ≤ b := fun b hb => (hl' ▸ h').not_le hb
    have h1 := (hspec (σ a)).1 ((hσf a).trans ((hspec a).2 ⟨le_rfl, hanot⟩))
    have h2 : σ a ⋖ a := (hasse_adj.1 (hσadj a)).elim (fun h => absurd h1.1 h.lt.not_ge) id
    obtain ⟨b, hb, hzb, hba⟩ := hρ.exists_covBy_ne h2 (hlt a (by rw [hl]; simp))
    have hbl := h.mem_iff_covBy.2 hb
    rw [hl, List.mem_append, List.mem_cons] at hbl
    rcases hbl with hbl | hbl | hbl
    · exact ⟨b, hbl, hzb.le⟩
    · exact absurd hbl hba
    · exact absurd hzb.le (h1.2 b (List.mem_reverse.2 hbl))
  -- the blocks
  obtain ⟨f, hfl, hf1, hf2, hf3⟩ := h.exists_firstCell hρ
  have hfa : ∀ a ∈ F :: m ++ [G], f a = a := fun a ha => by
    obtain ⟨u, v, hl⟩ := List.append_of_mem ha
    by_cases hv : v = []
    · have hGa : a = G := by
        subst hv
        exact (List.cons.inj (List.append_inj' hl rfl).2).1.symm
      exact hGa ▸ (hf2 G).2 (.inl rfl)
    · exact (hf1 u a v hl hv a).2 ⟨le_rfl, fun b hb => (hl ▸ h).not_le hb⟩
  let ι := {a // a ∈ F :: m ++ [G]}
  obtain ⟨τ, hτ, hτadj, hτB, hclosed⟩ := exists_matching_of_blocks (G := hasse P) (ι := ι)
    (B := fun i => Finset.univ.filter fun c => f c = i.1) (fun ⟨a, ha⟩ => by
      obtain ⟨u, v, hl⟩ := List.append_of_mem ha
      by_cases hv : v = []
      · have hGa : a = G := by
          subst hv
          exact (List.cons.inj (List.append_inj' hl rfl).2).1.symm
        subst hGa
        have h1 : (Finset.univ.filter fun c => f c = a) = {a, ⊤} := by
          ext c
          simp [hf2]
        exact h1 ▸ .edge (hasse_adj.2 (.inl hG))
      · obtain ⟨z₀, hz₀, hz₀u⟩ := h.exists_covBy_forall_not_le hρ hl hv
        have haG : a ∈ F :: m := by
          have hGv : G ∈ v := by
            obtain ⟨v', e, rfl⟩ := List.eq_nil_or_concat v |>.resolve_left hv
            have h1 : F :: m ++ [G] = (u ++ a :: v') ++ [e] := by simpa using hl
            have h2 := (List.cons.inj (List.append_inj' h1 rfl).2).1
            simp [h2]
          rw [List.mem_append, List.mem_singleton] at ha
          refine ha.resolve_right fun haG => ?_
          have hn := h.nodup
          rw [hl, List.nodup_append, List.nodup_cons] at hn
          exact hn.2.1.1 (haG ▸ hGv)
        refine isSplittable_newFaces (hbool a haG) (m := {z | z ⋖ a ∧ ∃ b ∈ u, z ≤ b})
          (fun z hz => hz.1) hz₀ (fun hz => ?_) fun c => ?_
        · obtain ⟨-, b, hb, hzb⟩ := hz
          exact hz₀u b hb hzb
        · rw [Finset.mem_filter, hf1 u a v hl hv]
          simp only [Finset.mem_univ, true_and]
          refine and_congr_right fun hca => ⟨fun hc z ⟨_, b, hb, hzb⟩ hcz => hc b hb
            (hcz.trans hzb), fun hc b hb hcb => ?_⟩
          obtain ⟨z, hz, hcz, hzu⟩ := (hl ▸ h).exists_covBy_le_partial hb hca hcb
          exact hc z ⟨hz, hzu⟩ hcz)
    (fun i j hij => Finset.disjoint_left.2 fun c hc hc' => hij (Subtype.ext
      ((Finset.mem_filter.1 hc).2.symm.trans (Finset.mem_filter.1 hc').2)))
    (fun c => ⟨⟨f c, hfl c⟩, by simp⟩) hσ (fun v => (hσadj v).ne') fun C hC hB => by
      -- the blocks are connected
      have hsame : ∀ c, c ∈ C ↔ f c ∈ C := fun c =>
        subset_or_disjoint_iff.2 (hB ⟨f c, hfl c⟩) c (f c)
          ⟨by simp, by simp [hfa (f c) (hfl c)]⟩
      have hC' : ∀ v, σ v ∈ C ↔ v ∈ C := fun v =>
        ⟨fun h => by rw [← hσ v]; exact hC _ h, hC v⟩
      have hcells : ∀ u v, F :: m ++ [G] = u ++ v → ∀ a ∈ u, (a ∈ C ↔ F ∈ C) := by
        intro u
        induction u using List.reverseRecOn with
        | nil => simp
        | append_singleton u a ih =>
          intro v hl b hb
          have hl' : F :: m ++ [G] = u ++ a :: v := by simpa using hl
          rw [List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact ih _ hl' b hb
          · rcases eq_or_ne u [] with rfl | hu
            · rw [(List.cons.inj hl').1]
            · obtain ⟨e, he, hle⟩ := hσcell u b v hl' hu
              rw [← hC', hsame]
              exact ih _ hl' _ (hf3 u _ hl' e he _ hle)
      have hall : ∀ c, c ∈ C ↔ F ∈ C := fun c =>
        (hsame c).trans (hcells _ [] (by simp) _ (hfl c))
      by_cases hFC : F ∈ C
      · exact .inr (Finset.eq_univ_of_forall fun c => (hall c).2 hFC)
      · exact .inl (Finset.eq_empty_of_forall_notMem fun c hc => hFC ((hall c).1 hc))
  have hτtop : τ ⊤ = G := by
    have h1 := hτB ⟨G, by simp⟩ ⊤ (by simp [hf2])
    exact ((hf2 _).1 (Finset.mem_filter.1 h1).2).resolve_right (hτadj ⊤).ne'
  have hcard : 3 ≤ Fintype.card P := by
    have h1 : ({F, G, ⊤} : Finset P).card = 3 := by
      refine Finset.card_eq_three.2 ⟨F, G, ⊤, fun h => hGF (h ▸ List.mem_cons_self), hF.ne, hG.ne,
        rfl⟩
    exact h1 ▸ Finset.card_le_univ _
  obtain ⟨p, hp, hp1, hp2, -⟩ :=
    Hamiltonicity.exists_isHamiltonianCycle hσ hτ hσadj hτadj hclosed hcard ⊤
  exact ⟨p, hp, hp1.trans hσtop, hp2.trans hτtop⟩

end TopComb.CellShelling
