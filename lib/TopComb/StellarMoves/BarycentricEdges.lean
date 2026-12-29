module

public import TopComb.StellarMoves.DerivedFlips
public import Mathlib.Order.PiLex

/-!
# From a complex to its barycentric subdivision by subdivisions of edges

The barycentric subdivision of a finite simplicial complex arises from the complex by a sequence of
subdivisions of edges; no inverse operations are needed.

For the proof the vertices are ordered linearly. The faces `F` with at least two vertices are
treated in the lexicographic order of the increasing sequences of their vertices, in which an
initial segment comes before the longer sequence. Let `m` be the largest vertex of `F` and
`F₀ = F ∖ {m}`. Then the vertex for `F` is inserted by the subdivision of the edge between the
vertices for `F₀` and `{m}`. The complexes of the sequence are given explicitly: a set of vertices
is a face if and only if the union of the corresponding faces is a face of `Δ` and any two of them
are comparable or have a union that has not been treated.

* `TopComb.StellarMoves.PartialDerived.complex`: the complexes of the sequence.
* `TopComb.StellarMoves.PartialDerived.IsStep.stellarSubdivision_complex`: a step of the sequence.
* `TopComb.StellarMoves.reflTransGen_barycentricSubdivision`: **every finite complex is connected to
  its barycentric subdivision by subdivisions of edges**.

## References

* F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

namespace PartialDerived

variable {ι : Type*} [LinearOrder ι]

open Classical in
/-- The lexicographic order in terms of functions: the value at `i` is `1` if `i` is an element of
`X`, it is `2` if `i ∉ X` and a larger element belongs to `X`, and it is `0` otherwise. -/
noncomputable def code (X : Finset ι) (i : ι) : Fin 3 :=
  if i ∈ X then 1 else if ∃ x ∈ X, i < x then 2 else 0

variable {X Y Z F F₀ : Finset ι} {m y d : ι}

theorem code_eq_code_of {i : ι} (h : i ∈ X ↔ i ∈ Y) (h' : (∃ x ∈ X, i < x) ↔ ∃ x ∈ Y, i < x) :
    code X i = code Y i := by
  simp only [code, h, h']

/-- The set `X` comes before `Y` in the lexicographic order of the increasing sequences. -/
def Before (X Y : Finset ι) : Prop := toLex (code X) < toLex (code Y)

theorem before_iff : Before X Y ↔ ∃ i, (∀ j < i, code X j = code Y j) ∧ code X i < code Y i :=
  Iff.rfl

/-- If `X` and `Y` agree below `d`, `d` belongs only to `X`, and `Y` has a larger element, then `X`
comes before `Y`. -/
theorem before_of_mem (hd : d ∈ X) (hd' : d ∉ Y) (hy : ∃ y ∈ Y, d < y)
    (h : ∀ j < d, j ∈ X ↔ j ∈ Y) : Before X Y := by
  refine before_iff.2 ⟨d, fun j hj => code_eq_code_of (h j hj) ?_, ?_⟩
  · obtain ⟨y, hy, hy'⟩ := hy
    exact iff_of_true ⟨d, hd, hj⟩ ⟨y, hy, hj.trans hy'⟩
  · simp [code, hd, hd', hy]

theorem code_injective : Function.Injective (code : Finset ι → ι → Fin 3) := by
  intro X Y h
  have h1 : ∀ (X : Finset ι) i, i ∈ X ↔ code X i = 1 := by
    intro X i
    by_cases h : i ∈ X
    · simp [code, h]
    · simp only [code, h, ite_false]
      split_ifs <;> simp
  ext i
  rw [h1 X, h1 Y, h]

theorem Before.trans (h : Before X Y) (h' : Before Y Z) : Before X Z := lt_trans h h'

theorem Before.asymm (h : Before X Y) : ¬ Before Y X := lt_asymm h

theorem before_irrefl (X : Finset ι) : ¬ Before X X := lt_irrefl _

variable [WellFoundedLT ι]

theorem before_trichotomy (X Y : Finset ι) : Before X Y ∨ X = Y ∨ Before Y X :=
  (lt_trichotomy (toLex (code X)) (toLex (code Y))).imp id
    (Or.imp (fun h => code_injective (toLex.injective h)) id)

/-- A set that contains `Y` comes before `Y`, or `Y` is an initial segment of it. -/
theorem before_or_of_ssubset (h : Y ⊂ Z) : Before Z Y ∨ ∀ y ∈ Y, ∀ z ∈ Z, z ∉ Y → y < z := by
  obtain ⟨d, ⟨hdZ, hdY⟩, hmin⟩ := wellFounded_lt.has_min {z | z ∈ Z ∧ z ∉ Y}
    (Finset.exists_of_ssubset h)
  by_cases h1 : ∃ y ∈ Y, d < y
  · refine .inl (before_of_mem hdZ hdY h1 fun j hj => ⟨fun h2 => ?_, fun h2 => h.subset h2⟩)
    by_contra h3
    exact hmin j ⟨h2, h3⟩ hj
  · push Not at h1
    refine .inr fun y hy z hz hz' => ?_
    refine lt_of_lt_of_le ((h1 y hy).lt_of_ne ?_) (not_lt.1 (hmin z ⟨hz, hz'⟩))
    rintro rfl
    exact hdY hy

/-- An initial segment comes before the longer set. -/
theorem before_insert_max (hm : ∀ x ∈ F₀, x < m) : Before F₀ (insert m F₀) := by
  obtain ⟨d, hd, hmin⟩ := wellFounded_lt.has_min {j | ∀ x ∈ F₀, x < j} ⟨m, hm⟩
  have hdF : d ∉ F₀ := fun h => lt_irrefl _ (hd d h)
  refine before_iff.2 ⟨d, fun j hj => ?_, ?_⟩
  · have hj' : ∃ x ∈ F₀, j ≤ x := by
      by_contra h
      push Not at h
      exact hmin j h hj
    have hjm : j ≠ m := by
      rintro rfl
      obtain ⟨x, hx, hx'⟩ := hj'
      exact absurd (hm x hx) (not_lt.2 hx')
    by_cases h : j ∈ F₀
    · simp [code, h]
    · obtain ⟨x, hx, hx'⟩ := hj'
      have h1 : ∃ x ∈ F₀, j < x := ⟨x, hx, hx'.lt_of_ne fun e => h (e ▸ hx)⟩
      have h2 : ∃ x ∈ insert m F₀, j < x := h1.imp fun _ h => ⟨Finset.mem_insert_of_mem h.1, h.2⟩
      have h3 : j ∉ insert m F₀ := fun h3 => (Finset.mem_insert.1 h3).elim hjm h
      rw [code, code, ite_eq_right h, ite_eq_right h3, ite_eq_left h1, ite_eq_left h2]
  · have h1 : ¬ ∃ x ∈ F₀, d < x := by
      rintro ⟨x, hx, h⟩
      exact lt_asymm h (hd x hx)
    have h0 : code F₀ d = 0 := by simp only [code, hdF, h1, ite_false]
    rw [h0]
    refine Fin.pos_of_ne_zero fun h => ?_
    have hdm : d ≤ m := not_lt.1 (hmin m hm)
    rcases hdm.eq_or_lt with rfl | hdm
    · simp [code] at h
    · have h2 : ∃ x ∈ insert m F₀, d < x := ⟨m, Finset.mem_insert_self _ _, hdm⟩
      simp only [code, h2, ite_true] at h
      split_ifs at h <;> simp at h

/-- The data of a step: `F = F₀ ∪ {m}` with the largest element `m`, and `S` is the set of all
faces with at least two vertices before `F`. -/
structure IsStep (Δ : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) (F₀ : Finset ι) (m : ι) :
    Prop where
  mem : insert m F₀ ∈ Δ
  nonempty : F₀.Nonempty
  lt : ∀ x ∈ F₀, x < m
  mem_iff : ∀ X, X ∈ S ↔ X ∈ Δ ∧ 2 ≤ X.card ∧ Before X (insert m F₀)

/-- Two sets are compatible if they are comparable or their union does not belong to `S`. -/
def Compat (S : Set (Finset ι)) (X Y : Finset ι) : Prop := X ⊆ Y ∨ Y ⊆ X ∨ X ∪ Y ∉ S

namespace IsStep

variable {Δ : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)} (h : IsStep Δ S F₀ m)

include h

omit [WellFoundedLT ι] in
theorem notMem : m ∉ F₀ := fun h' => lt_irrefl _ (h.lt m h')

omit [WellFoundedLT ι] in
theorem self_notMem : insert m F₀ ∉ S := fun h' => before_irrefl _ ((h.mem_iff _).1 h').2.2

theorem subset_of_mem (hX : X ∈ S) (hXF : X ⊆ insert m F₀) : X ⊆ F₀ ∧ m ∉ X := by
  have hne : X ≠ insert m F₀ := fun e => h.self_notMem (e ▸ hX)
  have hss := hXF.ssubset_of_ne hne
  have hm : m ∉ X := by
    intro hm
    rcases before_or_of_ssubset hss with h1 | h1
    · exact h1.asymm ((h.mem_iff _).1 hX).2.2
    · obtain ⟨z, hz, hz'⟩ := Finset.exists_of_ssubset hss
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hz' hm
      · exact lt_asymm (h1 m hm z (Finset.mem_insert_of_mem hz) hz') (h.lt z hz)
  exact ⟨(Finset.subset_insert_iff_of_notMem hm).1 hXF, hm⟩

/-- The union of two sets that are not comparable comes before one of them. -/
theorem union_mem (hX : X ∈ insert (insert m F₀) S) (hY : Y ∈ insert (insert m F₀) S)
    (hXY : ¬ X ⊆ Y) (hYX : ¬ Y ⊆ X) (hU : X ∪ Y ∈ Δ) : X ∪ Y ∈ S := by
  have hle : ∀ {X}, X ∈ insert (insert m F₀) S → ∀ {Z}, Before Z X → Before Z (insert m F₀) := by
    rintro X (rfl | hX) Z hZ
    exacts [hZ, hZ.trans ((h.mem_iff _).1 hX).2.2]
  have hc : ∀ {X}, X ∈ insert (insert m F₀) S → 2 ≤ X.card := by
    rintro X (rfl | hX)
    · rw [Finset.card_insert_of_notMem h.notMem]
      have := h.nonempty.card_pos
      omega
    · exact ((h.mem_iff _).1 hX).2.1
  refine (h.mem_iff _).2 ⟨hU, (hc hX).trans (Finset.card_le_card Finset.subset_union_left), ?_⟩
  have h1 : X ⊂ X ∪ Y := Finset.subset_union_left.ssubset_of_ne fun e =>
    hYX (e.symm ▸ Finset.subset_union_right)
  have h2 : Y ⊂ X ∪ Y := Finset.subset_union_right.ssubset_of_ne fun e =>
    hXY (e.symm ▸ Finset.subset_union_left)
  rcases before_or_of_ssubset h1 with h3 | h3
  · exact hle hX h3
  rcases before_or_of_ssubset h2 with h4 | h4
  · exact hle hY h4
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 hXY
  obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 hYX
  exact absurd (h3 x hx y (Finset.mem_union_right _ hy) hy')
    (lt_asymm (h4 y hy x (Finset.mem_union_left _ hx) hx'))

theorem before_self : Before F₀ (insert m F₀) := before_insert_max h.lt

theorem mem_or : F₀ ∈ S ∨ ∃ x, F₀ = {x} := by
  rcases Nat.lt_or_ge 1 F₀.card with h1 | h1
  · exact .inl ((h.mem_iff _).2 ⟨(Δ.isRelLowerSet_faces h.mem).2 (Finset.subset_insert _ _)
      h.nonempty, h1, h.before_self⟩)
  · exact .inr (Finset.card_eq_one.1 (le_antisymm h1 h.nonempty.card_pos))

/-- A vertex can be joined to `F` if and only if it can be joined to `F₀` and `{m}`. -/
theorem compat_iff (hX : X ∈ S ∨ ∃ x, X = {x}) (hU : X ∪ insert m F₀ ∈ Δ) :
    Compat (insert (insert m F₀) S) X (insert m F₀) ↔ Compat S X F₀ ∧ Compat S X {m} := by
  have hsub : ∀ {Z : Finset ι}, Z ⊆ X ∪ insert m F₀ → Z.Nonempty → Z ∈ Δ := fun h1 h2 =>
    (Δ.isRelLowerSet_faces hU).2 h1 h2
  have hmF := h.notMem
  by_cases hXF : X ⊆ insert m F₀
  · refine iff_of_true (.inl hXF) ?_
    by_cases hmX : m ∈ X
    · obtain ⟨x, rfl⟩ := hX.resolve_left fun h1 => (h.subset_of_mem h1 hXF).2 hmX
      obtain rfl := Finset.mem_singleton.1 hmX
      refine ⟨.inr (.inr ?_), .inl subset_rfl⟩
      rw [← Finset.insert_eq]
      exact h.self_notMem
    · have h1 := (Finset.subset_insert_iff_of_notMem hmX).1 hXF
      refine ⟨.inl h1, .inr (.inr fun h2 => ?_)⟩
      exact (h.subset_of_mem h2 (Finset.union_subset hXF (by simp))).2 (by simp)
  by_cases hFX : insert m F₀ ⊆ X
  · exact iff_of_true (.inr (.inl hFX)) ⟨.inr (.inl ((Finset.subset_insert _ _).trans hFX)),
      .inr (.inl (Finset.singleton_subset_iff.2 (hFX (Finset.mem_insert_self _ _))))⟩
  rcases hX with hX | ⟨y, rfl⟩
  · -- a set before `F` that is not comparable with `F`
    refine iff_of_false ?_ ?_
    · rintro (h1 | h1 | h1)
      exacts [hXF h1, hFX h1, h1 (.inr (h.union_mem (.inr hX) (.inl rfl) hXF hFX hU))]
    · rintro ⟨h1, h2⟩
      have hXb := ((h.mem_iff _).1 hX).2.2
      have hXc := ((h.mem_iff _).1 hX).2.1
      have hXF₀ : ¬ X ⊆ F₀ := fun h3 => hXF (h3.trans (Finset.subset_insert _ _))
      have h3 : F₀ ⊆ X := by
        by_contra h3
        have h4 : X ∪ F₀ ∉ S := (h1.resolve_left hXF₀).resolve_left h3
        have hU' : X ∪ F₀ ∈ Δ := hsub (Finset.union_subset_union_right (Finset.subset_insert _ _))
          (h.nonempty.mono Finset.subset_union_right)
        rcases h.mem_or with h5 | ⟨f, rfl⟩
        · exact h4 (h.union_mem (.inr hX) (.inr h5) hXF₀ h3 hU')
        · have hfX : f ∉ X := fun h5 => h3 (Finset.singleton_subset_iff.2 h5)
          refine h4 ((h.mem_iff _).2 ⟨hU', hXc.trans
            (Finset.card_le_card Finset.subset_union_left), ?_⟩)
          have hss : X ⊂ X ∪ {f} := Finset.subset_union_left.ssubset_of_ne fun e =>
            hfX (e.symm ▸ Finset.mem_union_right _ (Finset.mem_singleton_self f))
          rcases before_or_of_ssubset hss with h5 | h5
          · exact h5.trans hXb
          · have h6 : ∀ x ∈ X, x < f := fun x hx => h5 x hx f (by simp) hfX
            have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
            have hfm : f < m := h.lt f (Finset.mem_singleton_self f)
            refine before_of_mem (d := X.min' hXne)
              (Finset.mem_union_left _ (X.min'_mem hXne)) ?_ ⟨m, by simp, ?_⟩ ?_
            · have := h6 _ (X.min'_mem hXne)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨(this.trans hfm).ne, this.ne⟩
            · exact (h6 _ (X.min'_mem hXne)).trans hfm
            · intro j hj
              have h7 : j ∉ X := fun h7 => absurd (X.min'_le j h7) (not_le.2 hj)
              have h8 := hj.trans (h6 _ (X.min'_mem hXne))
              simp [h7, h8.ne, (h8.trans hfm).ne]
      have hmX : m ∉ X := fun h4 => hFX (Finset.insert_subset h4 h3)
      have h4 : X ∪ {m} ∉ S := by
        rcases h2 with h2 | h2 | h2
        · exact absurd (h2.trans (by simp)) hXF
        · exact absurd (Finset.singleton_subset_iff.1 h2) hmX
        · exact h2
      refine h4 ((h.mem_iff _).2 ⟨hsub (Finset.union_subset_union_right (by simp))
        ⟨m, by simp⟩, hXc.trans (Finset.card_le_card Finset.subset_union_left), ?_⟩)
      have hss : insert m F₀ ⊂ X ∪ {m} := by
        refine (Finset.insert_subset (by simp) (h3.trans Finset.subset_union_left)).ssubset_of_ne ?_
        intro e
        exact hXF (e ▸ Finset.subset_union_left)
      refine (before_or_of_ssubset hss).resolve_right fun h5 => ?_
      obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 hXF₀
      have h6 : ∀ z ∈ X, z ∉ F₀ → m < z := fun z hz hz' =>
        h5 m (Finset.mem_insert_self _ _) z (Finset.mem_union_left _ hz) fun h7 =>
          (Finset.mem_insert.1 h7).elim (fun e => hmX (e ▸ hz)) hz'
      refine hXb.asymm (before_of_mem (Finset.mem_insert_self _ _) hmX ⟨y, hy, h6 y hy hy'⟩ ?_)
      intro j hj
      refine ⟨fun h7 => h3 ((Finset.mem_insert.1 h7).resolve_left hj.ne), fun h7 => ?_⟩
      by_contra h8
      exact lt_asymm hj (h6 j h7 fun h9 => h8 (Finset.mem_insert_of_mem h9))
  · -- a vertex outside of `F`
    have hy : y ∉ insert m F₀ := fun h1 => hXF (Finset.singleton_subset_iff.2 h1)
    have hyF : y ∉ F₀ := fun h1 => hy (Finset.mem_insert_of_mem h1)
    have hym : y ≠ m := fun h1 => hy (h1 ▸ Finset.mem_insert_self _ _)
    have hF₀y : ¬ F₀ ⊆ {y} := fun h1 => by
      obtain ⟨x, hx⟩ := h.nonempty
      exact hyF (Finset.mem_singleton.1 (h1 hx) ▸ hx)
    have hcard : ∀ {Z : Finset ι}, Z.Nonempty → y ∉ Z → 2 ≤ ({y} ∪ Z).card := by
      intro Z hZ hyZ
      rw [← Finset.insert_eq, Finset.card_insert_of_notMem hyZ]
      have := hZ.card_pos
      omega
    have e1 : Compat (insert (insert m F₀) S) {y} (insert m F₀) ↔ {y} ∪ insert m F₀ ∉ S := by
      rw [Compat, or_iff_right hXF, or_iff_right hFX, Set.mem_insert_iff, not_or,
        and_iff_right fun e : {y} ∪ insert m F₀ = insert m F₀ => hy (e ▸ by simp)]
    have e2 : Compat S {y} F₀ ↔ {y} ∪ F₀ ∉ S := by
      rw [Compat, or_iff_right fun h1 => hyF (Finset.singleton_subset_iff.1 h1),
        or_iff_right hF₀y]
    have e3 : Compat S {y} {m} ↔ ({y} ∪ {m} : Finset ι) ∉ S := by
      rw [Compat, or_iff_right (by simpa using hym), or_iff_right (by simpa using hym.symm)]
    rw [e1, e2, e3]
    rcases lt_or_gt_of_ne hym with h1 | h1
    · refine iff_of_false (not_not.2 ((h.mem_iff _).2 ⟨hU, hcard (Finset.insert_nonempty _ _) hy,
        ?_⟩)) fun h2 => h2.1 ((h.mem_iff _).2 ⟨hsub (Finset.union_subset_union_right
          (Finset.subset_insert _ _)) ⟨y, by simp⟩, hcard h.nonempty hyF, ?_⟩)
      · refine before_of_mem (d := y) (by simp) hy ⟨m, by simp, h1⟩ fun j hj => ?_
        simp [hj.ne]
      · refine before_of_mem (d := y) (by simp) hy ⟨m, by simp, h1⟩ fun j hj => ?_
        simp [hj.ne, (hj.trans h1).ne]
    · refine iff_of_true (fun h2 => ((h.mem_iff _).1 h2).2.2.asymm ?_)
        ⟨fun h2 => ((h.mem_iff _).1 h2).2.2.asymm ?_, fun h2 => ((h.mem_iff _).1 h2).2.2.asymm ?_⟩
      · rw [← Finset.insert_eq]
        refine before_insert_max fun x hx => ?_
        rcases Finset.mem_insert.1 hx with rfl | hx
        exacts [h1, (h.lt x hx).trans h1]
      · refine before_of_mem (d := m) (by simp) (by simp [hym.symm, h.notMem]) ⟨y, by simp, h1⟩
          fun j hj => ?_
        simp [hj.ne, (hj.trans h1).ne]
      · obtain ⟨x, hx⟩ := h.nonempty
        have hxF : F₀.Nonempty := h.nonempty
        have hd := F₀.min'_mem hxF
        refine before_of_mem (d := F₀.min' hxF) (by simp [hd])
          (by simp [((h.lt _ hd).trans h1).ne, (h.lt _ hd).ne]) ⟨y, by simp, (h.lt _ hd).trans h1⟩
          fun j hj => ?_
        have h7 : j ∉ F₀ := fun h7 => absurd (F₀.min'_le j h7) (not_le.2 hj)
        simp [h7, (hj.trans (h.lt _ hd)).ne, (hj.trans ((h.lt _ hd).trans h1)).ne]

end IsStep

omit [WellFoundedLT ι] in
theorem Compat.symm {S : Set (Finset ι)} (h : Compat S X Y) : Compat S Y X := by
  rw [Compat, Finset.union_comm Y X]
  rcases h with h | h | h
  exacts [.inr (.inl h), .inl h, .inr (.inr h)]

omit [WellFoundedLT ι] in
theorem Compat.mono {S S' : Set (Finset ι)} (hS : S ⊆ S') (h : Compat S' X Y) : Compat S X Y :=
  h.imp_right (Or.imp_right fun h h' => h (hS h'))

/-- The complex after the insertion of the vertices for the faces in `S`. A set of faces of `Δ`,
each of which is a vertex of `Δ` or belongs to `S`, is a face if its union is a face of `Δ` and its
elements are pairwise compatible. -/
def complex (Δ : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    PreAbstractSimplicialComplex (Finset ι) where
  faces := {N | N.Nonempty ∧ N.biUnion id ∈ Δ ∧ (∀ X ∈ N, X ∈ Δ ∧ (X ∈ S ∨ ∃ x, X = {x})) ∧
    ∀ X ∈ N, ∀ Y ∈ N, Compat S X Y}
  isRelLowerSet_faces := by
    rintro N ⟨hN, h1, h2, h3⟩
    refine ⟨hN, fun M hM hM' => ⟨hM', ?_, fun X hX => h2 X (hM hX),
      fun X hX Y hY => h3 X (hM hX) Y (hM hY)⟩⟩
    refine (Δ.isRelLowerSet_faces h1).2 (Finset.biUnion_subset_biUnion_of_subset_left _ hM) ?_
    obtain ⟨X, hX⟩ := hM'
    exact (Δ.isRelLowerSet_faces (h2 X (hM hX)).1).1.mono (Finset.subset_biUnion_of_mem id hX)

variable {Δ : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)}

omit [WellFoundedLT ι] in
theorem mem_complex {N : Finset (Finset ι)} : N ∈ complex Δ S ↔ N.Nonempty ∧ N.biUnion id ∈ Δ ∧
    (∀ X ∈ N, X ∈ Δ ∧ (X ∈ S ∨ ∃ x, X = {x})) ∧ ∀ X ∈ N, ∀ Y ∈ N, Compat S X Y := Iff.rfl

namespace IsStep

variable (h : IsStep Δ S F₀ m)

include h

omit [WellFoundedLT ι] in
theorem ne_singleton (x : ι) : insert m F₀ ≠ {x} := by
  intro e
  have h1 := congrArg Finset.card e
  rw [Finset.card_insert_of_notMem h.notMem, Finset.card_singleton] at h1
  have := h.nonempty.card_pos
  omega

/-- Two compatible sets remain compatible unless they are the parts of `F`. -/
theorem compat_insert (hX : X ∈ S ∨ ∃ x, X = {x}) (hY : Y ∈ S ∨ ∃ x, Y = {x})
    (hXY : Compat S X Y) (h' : ¬ ((X = F₀ ∧ Y = {m}) ∨ (X = {m} ∧ Y = F₀))) :
    Compat (insert (insert m F₀) S) X Y := by
  by_cases h1 : X ⊆ Y
  · exact .inl h1
  by_cases h2 : Y ⊆ X
  · exact .inr (.inl h2)
  have h3 := (hXY.resolve_left h1).resolve_left h2
  refine .inr (.inr fun h4 => h' ?_)
  have h5 : X ∪ Y = insert m F₀ := h4.resolve_right h3
  -- the part that contains `m` is `{m}`
  have key : ∀ {X Y : Finset ι}, (X ∈ S ∨ ∃ x, X = {x}) → X ∪ Y = insert m F₀ → ¬ X ⊆ Y → m ∈ X →
      X = {m} ∧ Y = F₀ := by
    intro X Y hX h5 h1 hm
    have hXe : X = {m} := by
      rcases hX with hX | ⟨x, rfl⟩
      · exact absurd hm (h.subset_of_mem hX (h5 ▸ Finset.subset_union_left)).2
      · rw [Finset.mem_singleton.1 hm]
    subst hXe
    have hmY : m ∉ Y := fun h6 => h1 (Finset.singleton_subset_iff.2 h6)
    rw [← Finset.insert_eq] at h5
    exact ⟨rfl, by rw [← Finset.erase_insert hmY, h5, Finset.erase_insert h.notMem]⟩
  have hm : m ∈ X ∪ Y := h5 ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_union.1 hm with hm | hm
  · exact .inr (key hX h5 h1 hm)
  · exact .inl (key hY ((Finset.union_comm _ _).trans h5) h2 hm).symm

omit [WellFoundedLT ι] in
theorem not_compat : ¬ Compat (insert (insert m F₀) S) F₀ {m} := by
  have hm := h.notMem
  rintro (h1 | h1 | h1)
  · obtain ⟨x, hx⟩ := h.nonempty
    exact hm (Finset.mem_singleton.1 (h1 hx) ▸ hx)
  · exact hm (Finset.singleton_subset_iff.1 h1)
  · exact h1 (.inl (by rw [Finset.union_comm, ← Finset.insert_eq]))

/-- **A step of the subdivision.** The vertex for `F = F₀ ∪ {m}` is inserted by the subdivision of
the edge between `F₀` and `{m}`. -/
theorem stellarSubdivision_complex :
    stellarSubdivision (complex Δ S) {F₀, {m}} (insert m F₀) =
      complex Δ (insert (insert m F₀) S) := by
  have hFΔ := h.mem
  have hF₀Δ : F₀ ∈ Δ := (Δ.isRelLowerSet_faces hFΔ).2 (Finset.subset_insert _ _) h.nonempty
  have hmΔ : {m} ∈ Δ := (Δ.isRelLowerSet_faces hFΔ).2 (by simp) (Finset.singleton_nonempty m)
  have hS : S ⊆ insert (insert m F₀) S := Set.subset_insert _ _
  have hv₀ : F₀ ∈ S ∨ ∃ x, F₀ = {x} := h.mem_or
  have hvm : ({m} : Finset ι) ∈ S ∨ ∃ x, ({m} : Finset ι) = {x} := .inr ⟨m, rfl⟩
  have hsub : ∀ N : Finset (Finset ι), ({F₀, {m}} : Finset (Finset ι)) ⊆ N ↔ F₀ ∈ N ∧ {m} ∈ N :=
    fun N => by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  -- the pairs of vertices different from `F`
  have hpair : ∀ N : Finset (Finset ι), (∀ X ∈ N, X ∈ S ∨ ∃ x, X = {x}) →
      ((∀ X ∈ N, ∀ Y ∈ N, Compat (insert (insert m F₀) S) X Y) ↔
        (∀ X ∈ N, ∀ Y ∈ N, Compat S X Y) ∧ ¬ (F₀ ∈ N ∧ {m} ∈ N)) := by
    intro N hN
    constructor
    · exact fun h1 => ⟨fun X hX Y hY => (h1 X hX Y hY).mono hS,
        fun h2 => h.not_compat (h1 _ h2.1 _ h2.2)⟩
    · rintro ⟨h1, h2⟩ X hX Y hY
      refine h.compat_insert (hN X hX) (hN Y hY) (h1 X hX Y hY) ?_
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h2 ⟨hX, hY⟩, h2 ⟨hY, hX⟩]
  ext N
  change N ∈ stellarSubdivision _ _ _ ↔ N ∈ complex _ _
  rw [mem_stellarSubdivision_iff, mem_complex, hsub, hsub]
  by_cases hF : insert m F₀ ∈ N
  · obtain ⟨M, hM, rfl⟩ : ∃ M, insert m F₀ ∉ M ∧ insert (insert m F₀) M = N :=
      ⟨N.erase _, Finset.notMem_erase _ _, Finset.insert_erase hF⟩
    have hU : (M ∪ {F₀, {m}}).biUnion id = (insert (insert m F₀) M).biUnion id := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, id]
      constructor
      · rintro ⟨X, hX | rfl | rfl, hx⟩
        · exact ⟨X, .inr hX, hx⟩
        · exact ⟨_, .inl rfl, Finset.mem_insert_of_mem hx⟩
        · exact ⟨_, .inl rfl, by rw [Finset.mem_singleton.1 hx]; exact Finset.mem_insert_self _ _⟩
      · rintro ⟨X, rfl | hX, hx⟩
        · rcases Finset.mem_insert.1 hx with rfl | hx
          exacts [⟨{x}, .inr (.inr rfl), Finset.mem_singleton_self _⟩, ⟨F₀, .inr (.inl rfl), hx⟩]
        · exact ⟨X, .inl hX, hx⟩
    simp only [hF, not_true_eq_false, false_and, true_and, false_or, Finset.erase_insert hM,
      mem_complex, hU, Finset.insert_nonempty]
    have hun : ∀ X ∈ M, (insert (insert m F₀) M).biUnion id ∈ Δ → X ∪ insert m F₀ ∈ Δ :=
      fun X hX h1 => (Δ.isRelLowerSet_faces h1).2 (Finset.union_subset
        (Finset.subset_biUnion_of_mem id (Finset.mem_insert_of_mem hX))
        (Finset.subset_biUnion_of_mem id (Finset.mem_insert_self _ _)))
        ⟨m, by simp⟩
    constructor
    · rintro ⟨h1, -, h2, h3, h4⟩
      have hM' : ∀ X ∈ M, X ∈ S ∨ ∃ x, X = {x} := fun X hX => (h3 X (by simp [hX])).2
      have h5 := (hpair M hM').2 ⟨fun X hX Y hY => h4 X (by simp [hX]) Y (by simp [hY]), h1⟩
      have h6 : ∀ X ∈ M, Compat (insert (insert m F₀) S) X (insert m F₀) := fun X hX =>
        (h.compat_iff (hM' X hX) (hun X hX h2)).2
          ⟨h4 X (by simp [hX]) _ (by simp), h4 X (by simp [hX]) _ (by simp)⟩
      refine ⟨h2, ?_, ?_⟩
      · intro X hX
        rcases Finset.mem_insert.1 hX with rfl | hX
        · exact ⟨hFΔ, .inl (.inl rfl)⟩
        · exact ⟨(h3 X (by simp [hX])).1, (hM' X hX).imp_left fun h => .inr h⟩
      · intro X hX Y hY
        rcases Finset.mem_insert.1 hX with rfl | hX <;> rcases Finset.mem_insert.1 hY with rfl | hY
        exacts [.inl subset_rfl, (h6 Y hY).symm, h6 X hX, h5 X hX Y hY]
    · rintro ⟨h2, h3, h4⟩
      have hM' : ∀ X ∈ M, X ∈ S ∨ ∃ x, X = {x} := fun X hX => by
        rcases (h3 X (by simp [hX])).2 with (rfl | h5) | h5
        exacts [absurd hX hM, .inl h5, .inr h5]
      obtain ⟨h5, h6⟩ := (hpair M hM').1 fun X hX Y hY => h4 X (by simp [hX]) Y (by simp [hY])
      have h7 : ∀ X ∈ M, Compat S X F₀ ∧ Compat S X {m} := fun X hX =>
        (h.compat_iff (hM' X hX) (hun X hX h2)).1 (h4 X (by simp [hX]) _ (by simp))
      have h8 : Compat S F₀ {m} := .inr (.inr (by
        rw [Finset.union_comm, ← Finset.insert_eq]
        exact h.self_notMem))
      refine ⟨h6, ⟨F₀, by simp⟩, h2, ?_, ?_⟩
      · intro X hX
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with hX | rfl | rfl
        exacts [⟨(h3 X (by simp [hX])).1, hM' X hX⟩, ⟨hF₀Δ, hv₀⟩, ⟨hmΔ, hvm⟩]
      · intro X hX Y hY
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with hX | rfl | rfl <;> rcases hY with hY | rfl | rfl
        exacts [h5 X hX Y hY, (h7 X hX).1, (h7 X hX).2, (h7 Y hY).1.symm, .inl subset_rfl, h8,
          (h7 Y hY).2.symm, h8.symm, .inl subset_rfl]
  · simp only [hF, not_false_eq_true, true_and, false_and, or_false, mem_complex]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨h1, h2, fun X hX => ⟨(h3 X hX).1, (h3 X hX).2.imp_left fun h => .inr h⟩,
        (hpair N fun X hX => (h3 X hX).2).2 ⟨h4, h5⟩⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hN : ∀ X ∈ N, X ∈ S ∨ ∃ x, X = {x} := fun X hX => by
        rcases (h3 X hX).2 with (rfl | h5) | h5
        exacts [absurd hX hF, .inl h5, .inr h5]
      obtain ⟨h5, h6⟩ := (hpair N hN).1 h4
      exact ⟨⟨h1, h2, fun X hX => ⟨(h3 X hX).1, hN X hX⟩, h5⟩, h6⟩

theorem isEdgeSubdivision :
    IsEdgeSubdivision (complex Δ S) (complex Δ (insert (insert m F₀) S)) := by
  refine ⟨F₀, {m}, insert m F₀, ?_, ?_, ?_, h.stellarSubdivision_complex.symm⟩
  · rintro rfl
    exact h.notMem (Finset.mem_singleton_self m)
  · have h1 := h.stellarSubdivision_complex
    have h2 : ({insert m F₀} : Finset (Finset ι)) ∈ complex Δ (insert (insert m F₀) S) := by
      refine ⟨Finset.singleton_nonempty _, by simpa using h.mem, ?_, ?_⟩
      · intro X hX
        rw [Finset.mem_singleton.1 hX]
        exact ⟨h.mem, .inl (.inl rfl)⟩
      · intro X hX Y hY
        rw [Finset.mem_singleton.1 hX, Finset.mem_singleton.1 hY]
        exact .inl subset_rfl
    rw [← h1] at h2
    exact singleton_mem_stellarSubdivision_iff.1 h2
  · intro h1
    rcases (h1.2.2.1 _ (Finset.mem_singleton_self _)).2 with h2 | ⟨x, h2⟩
    exacts [h.self_notMem h2, h.ne_singleton x h2]

end IsStep

omit [WellFoundedLT ι] in
/-- The first complex of the sequence is `Δ`. -/
theorem complex_empty : complex Δ ∅ = Δ.map fun x => ({x} : Finset ι) := by
  ext N
  change N ∈ complex Δ ∅ ↔ N ∈ Δ.map _
  rw [mem_complex, mem_map_iff]
  have hb : ∀ σ : Finset ι, (σ.image fun x => ({x} : Finset ι)).biUnion id = σ := fun σ => by
    ext x
    simp
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨_, h2, ?_⟩
    ext X
    constructor
    · intro hX
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨Y, hY, hxY⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨y, rfl⟩ := (h3 Y hY).2.resolve_left id
      rwa [Finset.mem_singleton.1 hxY]
    · intro hX
      obtain ⟨x, rfl⟩ := (h3 X hX).2.resolve_left id
      exact Finset.mem_image.2 ⟨x, Finset.mem_biUnion.2 ⟨_, hX, by simp⟩, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨(Δ.isRelLowerSet_faces hσ).1.image _, by rwa [hb], ?_, fun X _ Y _ => .inr (.inr id)⟩
    intro X hX
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hX
    exact ⟨singleton_mem_of_mem hσ hx, .inr ⟨x, rfl⟩⟩

omit [WellFoundedLT ι] in
/-- The last complex of the sequence is the barycentric subdivision. -/
theorem complex_top : complex Δ {X | X ∈ Δ ∧ 2 ≤ X.card} = faceChains Δ := by
  ext N
  change N ∈ complex Δ _ ↔ N ∈ SimpleGraph.supportedCliqueComplex _ _
  rw [mem_complex, SimpleGraph.mem_supportedCliqueComplex_iff]
  refine and_congr_right fun hN => ?_
  constructor
  · rintro ⟨h2, h3, h4⟩
    refine ⟨fun X hX => (h3 X hX).1, fun X hX Y hY hXY => ?_⟩
    rw [SimpleGraph.fromRel_adj]
    refine ⟨hXY, ?_⟩
    by_contra h5
    rw [not_or] at h5
    refine ((h4 X hX Y hY).resolve_left h5.1).resolve_left h5.2 ⟨?_, ?_⟩
    · exact (Δ.isRelLowerSet_faces h2).2 (Finset.union_subset
        (Finset.subset_biUnion_of_mem id hX) (Finset.subset_biUnion_of_mem id hY))
        ((Δ.isRelLowerSet_faces (h3 X hX).1).1.mono Finset.subset_union_left)
    · obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 h5.1
      obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h5.2
      exact Finset.one_lt_card.2 ⟨x, Finset.mem_union_left _ hx, y, Finset.mem_union_right _ hy,
        fun e => hx' (e ▸ hy)⟩
  · rintro ⟨h2, h3⟩
    have h4 : ∀ X ∈ N, ∀ Y ∈ N, X ⊆ Y ∨ Y ⊆ X := by
      intro X hX Y hY
      by_cases e : X = Y
      · exact .inl e.subset
      · exact ((SimpleGraph.fromRel_adj _ _ _).1 (h3 hX hY e)).2
    refine ⟨?_, fun X hX => ⟨h2 hX, ?_⟩, fun X hX Y hY => ?_⟩
    · obtain ⟨X, hX, hmax⟩ := N.exists_max_image Finset.card hN
      have : N.biUnion id = X := by
        refine (Finset.biUnion_subset.2 fun Y hY => ?_).antisymm
          (Finset.subset_biUnion_of_mem id hX)
        rcases h4 Y hY X hX with h | h
        · exact h
        · exact (Finset.eq_of_subset_of_card_le h (hmax Y hY)).superset
      rw [this]
      exact h2 hX
    · have h5 := (Δ.isRelLowerSet_faces (h2 hX)).1.card_pos
      rcases Nat.lt_or_ge 1 X.card with h6 | h6
      exacts [.inl ⟨h2 hX, h6⟩, .inr (Finset.card_eq_one.1 (le_antisymm h6 h5))]
    · exact (h4 X hX Y hY).imp_right .inl

/-- The steps for a finite initial segment of the faces with at least two vertices. -/
theorem reflTransGen_complex (S : Finset (Finset ι)) (hS : ∀ X ∈ S, X ∈ Δ ∧ 2 ≤ X.card)
    (hS' : ∀ X ∈ S, ∀ Y ∈ Δ, 2 ≤ Y.card → Before Y X → Y ∈ S) :
    Relation.ReflTransGen IsEdgeSubdivision (complex Δ ∅) (complex Δ S) := by
  induction hn : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.1 hn, Finset.coe_empty]
  | succ n ih =>
    obtain ⟨F, hF, hmax⟩ := S.exists_max_image (fun X => toLex (code X))
      (Finset.card_pos.1 (by omega))
    have hmax' : ∀ X ∈ S, ¬ Before F X := fun X hX => not_lt.2 (hmax X hX)
    have hFne : F.Nonempty := (Δ.isRelLowerSet_faces (hS F hF).1).1
    have hFc := (hS F hF).2
    have e : insert (F.max' hFne) (F.erase (F.max' hFne)) = F :=
      Finset.insert_erase (F.max'_mem hFne)
    have hstep : IsStep Δ (S.erase F : Finset (Finset ι)) (F.erase (F.max' hFne))
        (F.max' hFne) := by
      refine ⟨by rw [e]; exact (hS F hF).1, ?_, fun x hx => ?_, fun X => ?_⟩
      · rw [← Finset.card_pos, Finset.card_erase_of_mem (F.max'_mem hFne)]
        omega
      · exact F.lt_max'_of_mem_erase_max' hFne hx
      · rw [e, Finset.mem_coe, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(hS X h2).1, (hS X h2).2,
            ((before_trichotomy X F).resolve_right (not_or.2 ⟨h1, hmax' X h2⟩))⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨fun e => before_irrefl _ (e ▸ h3), hS' F hF X h1 h2 h3⟩
    have h1 := hstep.isEdgeSubdivision
    rw [e, ← Finset.coe_insert, Finset.insert_erase hF] at h1
    refine (ih (S.erase F) (fun X hX => hS X (Finset.mem_of_mem_erase hX)) ?_ ?_).tail h1
    · intro X hX Y hY hYc hYX
      refine Finset.mem_erase.2 ⟨?_, hS' X (Finset.mem_of_mem_erase hX) Y hY hYc hYX⟩
      rintro rfl
      exact hmax' X (Finset.mem_of_mem_erase hX) hYX
    · rw [Finset.card_erase_of_mem hF, hn]
      rfl

theorem reflTransGen_faceChains (hΔ : Δ.faces.Finite) :
    Relation.ReflTransGen IsEdgeSubdivision (Δ.map fun x => ({x} : Finset ι)) (faceChains Δ) := by
  have hfin : {X | X ∈ Δ ∧ 2 ≤ X.card}.Finite := hΔ.subset fun X hX => hX.1
  have h := reflTransGen_complex (Δ := Δ) hfin.toFinset (fun X hX => hfin.mem_toFinset.1 hX)
    fun X _ Y hY hYc _ => hfin.mem_toFinset.2 ⟨hY, hYc⟩
  rwa [hfin.coe_toFinset, complex_empty, complex_top] at h

end PartialDerived

section Barycentric

variable {ι : Type*} [DecidableEq ι] {Δ : PreAbstractSimplicialComplex ι}

/-- The complex of the chains of faces is the image of the barycentric subdivision in the type of
all finite sets. -/
theorem map_barycentricSubdivision (Δ : PreAbstractSimplicialComplex ι) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Δ).toPreAbstractSimplicialComplex.map (fun σ : TauCeti.SetLike.Face Δ => (σ : Finset ι)) =
      faceChains Δ := by
  ext N
  change N ∈ PreAbstractSimplicialComplex.map _ _ ↔ N ∈ SimpleGraph.supportedCliqueComplex _ _
  rw [mem_map_iff, SimpleGraph.mem_supportedCliqueComplex_iff]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hne, hch⟩ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.1 hρ
    refine ⟨hne.image _, fun X hX => ?_, fun X hX Y hY hXY => ?_⟩
    · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hX)
      exact σ.2
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hX)
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hY)
      exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hXY, hch σ hσ τ hτ⟩
  · rintro ⟨hne, hS, hcl⟩
    refine ⟨N.attach.image fun X => ⟨X.1, hS X.2⟩,
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.2
        ⟨hne.attach.image _, ?_⟩, ?_⟩
    · simp only [Finset.mem_image]
      rintro _ ⟨X, -, rfl⟩ _ ⟨Y, -, rfl⟩
      by_cases e : X.1 = Y.1
      · exact .inl e.subset
      · exact ((SimpleGraph.fromRel_adj _ _ _).1 (hcl X.2 Y.2 e)).2
    · rw [Finset.image_image]
      exact Finset.attach_image_val

/-- **From a complex to its barycentric subdivision.** Every finite simplicial complex `Δ` is
connected to its barycentric subdivision by a sequence of subdivisions of edges. Both complexes are
regarded as complexes on the type of the finite sets of vertices, and a vertex `x` of `Δ`
corresponds to `{x}`. This is Proposition 3.1 of F. H. Lutz, E. Nevo, *Stellar theory for flag
complexes*, arXiv:1302.5197. -/
theorem reflTransGen_barycentricSubdivision (hΔ : Δ.faces.Finite) :
    Relation.ReflTransGen IsEdgeSubdivision (Δ.map fun x => ({x} : Finset ι))
      ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex.map
          fun σ : TauCeti.SetLike.Face Δ => (σ : Finset ι)) := by
  rw [map_barycentricSubdivision]
  obtain ⟨o, ho⟩ := exists_wellFoundedLT ι
  have h := PartialDerived.reflTransGen_faceChains (Δ := Δ) hΔ
  convert h

/-- A finite complex and the complex of its chains of faces have the same edge type; for a flag
complex all complexes of the sequence are flag complexes. -/
theorem sameEdgeType_self_faceChains [Countable ι] {b : Prop} (hΔ : Δ.faces.Finite)
    (hf : b → Δ.IsFlag) : SameEdgeType b Δ (faceChains Δ) := by
  have hinj : Function.Injective fun x => ({x} : Finset ι) := Finset.singleton_injective
  have h := reflTransGen_barycentricSubdivision hΔ
  rw [map_barycentricSubdivision] at h
  have hm : (Δ.map fun x => ({x} : Finset ι)).faces.Finite := by
    rw [faces_map]; exact hΔ.image _
  exact (SameEdgeType.of_map hΔ hinj.injOn).trans hm
    (.of_edgeConnected (.of_reflTransGen h fun hb => isFlag_map hinj.injOn (hf hb)))

end Barycentric

end TopComb.StellarMoves
