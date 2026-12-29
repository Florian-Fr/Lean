module

public import TopComb.GraphAsymptotics.AuxiliaryModules
public import TopComb.GraphAsymptotics.BaseEstimate
public import TopComb.GraphAsymptotics.PartTensor
public import TopComb.GraphAsymptotics.SwiatkowskiComplex
public import TopComb.GraphBraid.StarDecomposition

/-!
# Auxiliary modules as modules of tuples

If only the types `A` and `S` occur, then an auxiliary module has a basis of tuples: there is a
multiset for each vertex with the type `S`, and there are words for the half-edges at the other
vertices. The letters at the inner ends at the vertices with a multiset act as zero, and they do not
occur in the cones for the midpoints of the edges. For a graph this identifies the module of the
families of words for the half-edges, and the homology of its iterated cone over the vertices of
degree at least three is a direct sum of auxiliary modules.

## Main results

* `TopComb.GraphAsymptotics.nonempty_auxFunctor_iso`: **the auxiliary modules with the types `A` and
  `S`.**
* `TopComb.GraphAsymptotics.coneTorKillIso`: the functors `Tor_p` commute with `killEnds S`.
* `TopComb.Multigraph.isStarDatum_vertexDatum`: the cone datum of a vertex of degree at least three.
* `TopComb.Multigraph.nonempty_auxFunctor_iso_starPlacement`,
  `TopComb.Multigraph.letterDim_coneTor_auxFunctor`: the case of a graph.
* `TopComb.Multigraph.nonempty_homology_iteratedCone_edgeWordModule_iso`: **the homology of the
  iterated cone for a graph.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Lemma 6.4 and Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Function
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {H V : Type u} [Fintype H] [Finite V] {f : H → V} {I : Type} {F : Type u} [Field F]

/-! ### The induction over the vertices -/

omit [Fintype H] [Finite V] in
/-- The tuples for the vertices in `U'` are a part of the tuples for the vertices in `U`. -/
theorem isPart_piecePlacement {R R' U U' : Set V} (hU : U' ⊆ U) (hR : ∀ v ∈ U', v ∈ R' ↔ v ∈ R) :
    EndPlacement.IsPart (piecePlacement f R' U') (piecePlacement f R U)
      (fun h => ⟨h.1, hU h.2.1, fun h' => h.2.2 ((hR _ h.2.1).2 h')⟩)
      (fun v => ⟨v.1, hU v.2.1, (hR _ v.2.1).1 v.2.2⟩) where
  injective_left _ _ h := Subtype.ext (Subtype.mk.inj h)
  injective_right _ _ h := Subtype.ext (Subtype.mk.inj h)
  place_of_some {x y} h := by
    by_cases h1 : f x.1 ∈ U'
    · by_cases h2 : f x.1 ∈ R'
      · rw [piecePlacement_place_set h1 h2] at h
        obtain rfl := Option.some_injective _ h
        exact piecePlacement_place_set (hU h1) ((hR _ h1).1 h2)
      · rw [piecePlacement_place_word h1 h2] at h
        obtain rfl := Option.some_injective _ h
        exact piecePlacement_place_word (hU h1) fun h' => h2 ((hR _ h1).2 h')
    · cases (piecePlacement_place_eq_none_iff.2 h1).symm.trans h
  ne_of_none {x z} h h' y hy := by
    have h1 := piecePlacement_place_eq_none_iff.1 h
    have h2 : f x.1 ∈ U := by_contra fun h2 => by
      cases (piecePlacement_place_eq_none_iff.2 h2).symm.trans h'
    by_cases h3 : f x.1 ∈ R
    · rw [piecePlacement_place_set h2 h3] at h'
      obtain rfl := Option.some_injective _ h'
      rcases y with y | m
      · cases hy
      · have h4 : f x.1 = m.1 := congrArg Subtype.val (Sum.inr_injective hy)
        exact h1 (h4 ▸ m.2.1)
    · rw [piecePlacement_place_word h2 h3] at h'
      obtain rfl := Option.some_injective _ h'
      rcases y with y | m
      · have h4 : x.1 = y.1.1 := congrArg Subtype.val (Sum.inl_injective hy)
        exact h1 (h4 ▸ y.1.2.1)
      · cases hy

/-- **One more vertex**: the tensor product with the words or the multiset of a vertex. -/
theorem nonempty_tensor_piece_iso {R R' U : Set V} {v : V} (hv : v ∉ U) (hR : v ∈ R' ↔ v ∈ R) :
    Nonempty ((pieceSet f R' {v} I).tensor.obj ((piecePlacement f R U).partModule I F) ≅
      (piecePlacement f R (insert v U)).partModule I F) := by
  refine EndPlacement.nonempty_tensor_partModule_iso I F
    (isPart_piecePlacement (Set.singleton_subset_iff.2 (Set.mem_insert v U))
      (by rintro _ rfl; exact hR))
    (isPart_piecePlacement (Set.subset_insert v U) fun _ _ => Iff.rfl) ?_ ?_ ?_ ?_
  · refine ⟨?_, fun ⟨h, h1, h2⟩ => ?_⟩
    · rintro (x | x) (y | y) h <;> replace h := congrArg Subtype.val h
      exacts [congrArg _ (Subtype.ext h), (hv (x.2.1 ▸ (show x.1 = y.1 from h) ▸ y.2.1)).elim,
        (hv (y.2.1 ▸ (show x.1 = y.1 from h) ▸ x.2.1)).elim, congrArg _ (Subtype.ext h)]
    · rcases h1 with h1 | h1
      exacts [⟨.inl ⟨h, h1, fun h' => h2 (h1.symm ▸ hR.1 (h1 ▸ h'))⟩, rfl⟩, ⟨.inr ⟨h, h1, h2⟩, rfl⟩]
  · refine ⟨?_, fun ⟨u, h1, h2⟩ => ?_⟩
    · rintro (x | x) (y | y) h <;> replace h := congrArg Subtype.val h
      exacts [congrArg _ (Subtype.ext h), (hv (x.2.1 ▸ (show x.1 = y.1 from h) ▸ y.2.1)).elim,
        (hv (y.2.1 ▸ (show x.1 = y.1 from h) ▸ x.2.1)).elim, congrArg _ (Subtype.ext h)]
    · rcases h1 with h1 | h1
      exacts [⟨.inl ⟨u, h1, h1.symm ▸ hR.2 (h1 ▸ h2)⟩, rfl⟩, ⟨.inr ⟨u, h1, h2⟩, rfl⟩]
  · simp only [piecePlacement_place_eq_none_iff]
    exact fun x h1 h2 h3 => h3.elim h1 h2
  · intro x h
    rw [Ne, piecePlacement_place_eq_none_iff, not_not] at h
    exact piecePlacement_place_eq_none_iff.2 fun h' => hv (h ▸ h')

/-- The letters at the ends in `S` and in `S'` act as zero. -/
def killKillObjIso (S S' : Set (H × Bool)) (D : LetterModule (H × Bool) I F) :
    (killEnds S').obj ((killEnds S).obj D) ≅ (killEnds (S ∪ S')).obj D :=
  NatIso.ofComponents (fun c => Iso.refl _) fun {c d} w => by
    have h1 : ((killEnds S').obj ((killEnds S).obj D)).map w =
        ((killEnds (S ∪ S')).obj D).map w := by
      by_cases h' : ∀ x ∈ S', w.word x = []
      · rw [killEnds_obj_map w h']
        by_cases h : ∀ x ∈ S, w.word x = []
        · rw [killEnds_obj_map w h, killEnds_obj_map (S := S ∪ S') w fun x hx =>
            hx.elim (h x) (h' x)]
        · rw [killEnds_obj_map_eq_zero w h, killEnds_obj_map_eq_zero (S := S ∪ S') w fun h1 =>
            h fun x hx => h1 x (.inl hx)]
          rfl
      · rw [killEnds_obj_map_eq_zero w h', killEnds_obj_map_eq_zero (S := S ∪ S') w fun h1 =>
          h' fun x hx => h1 x (.inr hx)]
        rfl
    exact (Category.comp_id _).trans (h1.trans (Category.id_comp _).symm)

/-- If there are no ends in `S`, then nothing changes. -/
def killEmptyIso (D : LetterModule (H × Bool) I F) : (killEnds ∅).obj D ≅ D :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun w => (Category.comp_id _).trans
    ((killEnds_obj_map (S := ∅) w fun _ hx => hx.elim).trans (Category.id_comp _).symm)

/-- **The auxiliary modules with the types `A` and `S`** are modules of tuples: there is a multiset
for each vertex in the list with the type `S`, and there are words for the half-edges at the other
vertices. The letters at the inner ends at the vertices with a multiset act as zero. -/
theorem nonempty_auxFunctor_iso {w : V → ConeDatum (H × Bool)} {t : V → StarType} {U R : Set V}
    (hR : ∀ v ∈ U, v ∉ R) {l : List V} (hl : ∀ v ∈ l, IsStarDatum f v (w v)) (hn : l.Nodup)
    (hU : ∀ v ∈ l, v ∉ U) (ht : ∀ v ∈ l, t v = .words ∧ v ∉ R ∨ t v = .sets ∧ v ∈ R) :
    Nonempty ((auxFunctor f I w F t l).obj ((piecePlacement f ∅ U).partModule I F) ≅
      (killEnds {x | f x.1 ∈ l ∧ f x.1 ∈ R ∧ x.2 = false}).obj
        ((piecePlacement f R ({v | v ∈ l} ∪ U)).partModule I F)) := by
  induction l with
  | nil =>
    obtain ⟨e⟩ := EndPlacement.nonempty_partModule_iso I F
      (isPart_piecePlacement (f := f) (R := R) (R' := ∅) (Set.Subset.refl U) fun v hv =>
        iff_of_false id (hR v hv))
      ⟨fun _ _ h => Subtype.ext (Subtype.mk.inj h), fun h => ⟨⟨h.1, h.2.1, id⟩, rfl⟩⟩
      ⟨fun _ _ h => Subtype.ext (Subtype.mk.inj h), fun v => (hR _ v.2.1 v.2.2).elim⟩
      fun x hx => piecePlacement_place_eq_none_iff.2 (piecePlacement_place_eq_none_iff.1 hx)
    have h1 : ({v | v ∈ ([] : List V)} ∪ U) = U := by simp
    have h2 : {x : H × Bool | f x.1 ∈ ([] : List V) ∧ f x.1 ∈ R ∧ x.2 = false} = ∅ := by simp
    rw [h1, h2]
    exact ⟨e.symm ≪≫ (killEmptyIso _).symm⟩
  | cons v l ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨e⟩ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)) hn
      (fun v hv => hU v (List.mem_cons_of_mem _ hv)) fun v hv => ht v (List.mem_cons_of_mem _ hv)
    have hv' := hl v List.mem_cons_self
    have h1 : ({u | u ∈ v :: l} ∪ U) = insert v ({u | u ∈ l} ∪ U) := by
      ext u; simp [or_assoc]
    have h2 : v ∉ {u | u ∈ l} ∪ U := fun h => h.elim hv (hU v List.mem_cons_self)
    have h3 (R' : Set V) : Disjoint {x | f x.1 ∈ l ∧ f x.1 ∈ R ∧ x.2 = false}
        (pieceSet f R' {v} I).ends := by
      rw [pieceSet_ends]
      exact Set.disjoint_left.2 fun x hx hx' => hv ((show f x.1 = v from hx') ▸ hx.1)
    let h7 (Q : LetterSet (H × Bool) I) {S : Set (H × Bool)} (h : Disjoint S Q.ends)
        {D M N : LetterModule (H × Bool) I F} (e : D ≅ (killEnds S).obj M)
        (e' : Q.tensor.obj M ≅ N) : Q.tensor.obj D ≅ (killEnds S).obj N :=
      Q.tensor.mapIso e ≪≫ (LetterSet.killTensorIso h).app M ≪≫ (killEnds S).mapIso e'
    rw [h1, auxFunctor]
    rcases ht v List.mem_cons_self with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · obtain ⟨e'⟩ := nonempty_tensor_piece_iso (f := f) (I := I) (F := F) (R' := ∅) h2
        (iff_of_false id h5)
      have h6 : {x : H × Bool | f x.1 ∈ v :: l ∧ f x.1 ∈ R ∧ x.2 = false} =
          {x | f x.1 ∈ l ∧ f x.1 ∈ R ∧ x.2 = false} := by
        ext x
        refine and_congr_left fun h => List.mem_cons.trans (or_iff_right fun h' => h5 (h' ▸ h.1))
      rw [h4, h6]
      exact ⟨h7 (starWords f I v) (h3 ∅) e e'⟩
    · obtain ⟨e'⟩ := nonempty_tensor_piece_iso (f := f) (I := I) (F := F) (R' := Set.univ) h2
        (iff_of_true trivial h5)
      have h6 : {x : H × Bool | f x.1 ∈ v :: l ∧ f x.1 ∈ R ∧ x.2 = false} =
          {x | f x.1 ∈ l ∧ f x.1 ∈ R ∧ x.2 = false} ∪ (w v).ends := by
        rw [hv'.ends_eq]
        ext x
        change f x.1 ∈ v :: l ∧ _ ↔ (f x.1 ∈ l ∧ _) ∨ _
        rw [List.mem_cons, or_and_right, or_comm]
        exact or_congr_right ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.symm ▸ h5, h.2⟩⟩
      rw [h4, h6]
      exact ⟨(cokernelStarMapIso hv').app _ ≪≫ (killEnds (w v).ends).mapIso
        (h7 (starSets f I v) (h3 Set.univ) e e') ≪≫ killKillObjIso _ _ _⟩

/-- **The functors `Tor_p` commute with `killEnds S`** if the ends in `S` are not ends of the pairs
of the cones. -/
def coneTorKillIso {X : Type u} [Fintype X] {l : List (ConeDatum X)} {S : Set X}
    (h : ∀ v ∈ l, Disjoint v.ends S) (p : ℕ) (M : LetterModule X I F) :
    (coneTor l p).obj ((killEnds S).obj M) ≅ (killEnds S).obj ((coneTor l p).obj M) :=
  (HomologicalComplex.homologyFunctor _ _ p).mapIso ((iteratedCone l).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex (killEnds S) (.down ℕ) 0).app M).symm ≪≫
      iteratedConeIso l (fun v hv => vertexCommuteKill (h v hv)) _) ≪≫
        homologyObjIso (killEnds S) _ p

/-! ### Families of words as tuples -/

namespace EndPlacement

open WordsAndSets

variable {W M : Type u} {ε : EndPlacement (H × Bool) W M} {i : W} {h : H}

omit [Fintype H] in
theorem word_addLetters_self (b : Bool) (u : List I) (p : WordsAndSets W M I) :
    (addLetters (some (.inl (i, b))) u p).word i =
      bif b then p.word i ++ u.reverse else u ++ p.word i := by
  induction u with
  | nil => cases b; exacts [rfl, (List.append_nil _).symm]
  | cons l u ih => cases b <;> simp_all [addLetters_cons, addLetter]

/-- The word of a half-edge after the addition of letters at all ends. -/
theorem word_act (hi : ∀ b, ε.place (h, b) = some (.inl (i, b))) (w : H × Bool → List I)
    (p : WordsAndSets W M I) :
    (ε.act w p).word i = w (h, false) ++ (p.word i ++ (w (h, true)).reverse) := by
  have key (s : Finset (H × Bool)) : (s.noncommProd (fun x => addLetters (ε.place x) (w x))
      (ε.pairwise_commute s w) p).word i = (if (h, false) ∈ s then w (h, false) else []) ++
        (p.word i ++ if (h, true) ∈ s then (w (h, true)).reverse else []) := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert x s hs ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hs]
      refine Eq.trans (b := (addLetters (ε.place x) (w x) _).word i) rfl ?_
      by_cases hx : x.1 = h
      · obtain ⟨x, b⟩ := x
        obtain rfl : x = h := hx
        rw [hi, word_addLetters_self, ih]
        cases b <;> simp [hs]
      · have h1 (u : List I) (q : WordsAndSets W M I) :
            (addLetters (ε.place x) u q).word i = q.word i := by
          rcases h2 : ε.place x with _ | z
          · rw [addLetters_none]; rfl
          induction u with
          | nil => rfl
          | cons l u ih =>
            refine (addLetter_word_of_ne (fun h3 => ?_) l _).trans ih
            rcases z with ⟨j, b⟩ | m
            · obtain rfl : j = i := Sum.inl_injective h3
              exact hx (congrArg Prod.fst (ε.eq_of_eq h2 (hi b)))
            · cases h3
        have h2 (b : Bool) : (h, b) ≠ x := fun h' => hx (h' ▸ rfl)
        simp [h1, ih, h2]
  exact (key Finset.univ).trans (by simp)

end EndPlacement

/-- **Families of words as tuples**: the letter module of the families of words for the half-edges.
-/
theorem nonempty_edgeWordModule_iso_piece : Nonempty (Multigraph.edgeWordModule H I F ≅
    (piecePlacement f ∅ Set.univ).partModule I F) := by
  let e : {h // f h ∈ Set.univ ∧ f h ∉ (∅ : Set V)} ≃ H :=
    ⟨Subtype.val, fun h => ⟨h, trivial, id⟩, fun _ => rfl, fun _ => rfl⟩
  have : IsEmpty {v : V // v ∈ Set.univ ∧ v ∈ (∅ : Set V)} := ⟨fun v => v.2.2⟩
  let g (c : Multiset I) : Multigraph.EdgeWords H c ≃
      WordsAndSets.Part {h // f h ∈ Set.univ ∧ f h ∉ (∅ : Set V)}
        {v : V // v ∈ Set.univ ∧ v ∈ (∅ : Set V)} c :=
    { toFun x := ⟨⟨fun i => x.1 i.1, fun v => isEmptyElim v⟩, by
        rw [WordsAndSets.content_of_isEmpty]
        exact (finsum_comp_equiv e (f := fun h => (x.1 h : Multiset I))).trans
          ((finsum_eq_sum_of_fintype _).trans x.2)⟩
      invFun p := ⟨fun h => p.1.word (e.symm h), by
        refine Eq.trans ?_ ((WordsAndSets.content_of_isEmpty p.1).symm.trans p.2)
        rw [← finsum_eq_sum_of_fintype]
        exact finsum_comp_equiv e.symm (f := fun i => (p.1.word i : Multiset I))⟩
      left_inv _ := rfl
      right_inv p := Subtype.ext (WordsAndSets.ext rfl (funext fun v => isEmptyElim v)) }
  refine ⟨NatIso.ofComponents (fun c => (Finsupp.domLCongr (g c.content)).toModuleIso)
    fun {c d} w => ModuleCat.hom_ext (Finsupp.lhom_ext fun x r => ?_)⟩
  have hw : ∀ x, (piecePlacement f ∅ Set.univ).place x = none → w.word x = [] := fun x hx =>
    (piecePlacement_place_eq_none_iff.1 hx trivial).elim
  refine (congrArg (Finsupp.domLCongr (M := F) (R := F) (g d.content))
    (Multigraph.edgeWordModule_map_single F w x r)).trans ?_
  refine (Finsupp.domLCongr_single (R := F) (g d.content) _ r).trans (Eq.trans ?_
    (congrArg (((piecePlacement f ∅ Set.univ).partModule I F).map w)
      (Finsupp.domLCongr_single (R := F) (g c.content) x r)).symm)
  refine (congrArg (Finsupp.single · r) (Subtype.ext (WordsAndSets.ext (funext fun i => ?_)
    (funext fun v => isEmptyElim v)))).trans
      ((piecePlacement f ∅ Set.univ).partModule_map_single w hw _ r).symm
  exact (EndPlacement.word_act (fun b => piecePlacement_place_word (x := (i.1, b)) i.2.1 i.2.2)
    w.word (g c.content x).1).symm

end TopComb.GraphAsymptotics

/-! ### Graphs -/

namespace TopComb.Multigraph

open GraphAsymptotics

variable {V E : Type u} [Finite V] [Fintype E] (Γ : Multigraph V E) (I : Type)
  (F : Type u) [Field F]

/-- **The words at the leaves**: the letter module of the families of words for the half-edges at
the vertices of degree less than three. -/
abbrev leafWords : LetterModule ((E × Bool) × Bool) I F :=
  (piecePlacement (fun h : E × Bool => Γ.ends h.1 h.2) ∅ {v | ¬3 ≤ Γ.degree v}).partModule I F

/-- The inner ends of the half-edges at the vertices of degree at least three outside `Q`. -/
def starInnerEnds (Q : Set V) : Set ((E × Bool) × Bool) :=
  {x | Γ.IsStarCenter Q (Γ.ends x.1.1 x.1.2) ∧ x.2 = false}

variable {Γ I F}

theorem nonempty_starPlacement_iso (Q : Set V) : Nonempty
    ((piecePlacement (fun h : E × Bool => Γ.ends h.1 h.2) {v | Γ.IsStarCenter Q v} Set.univ
      ).partModule I F ≅ (Γ.starPlacement Q).partModule I F) := by
  let a (h : Γ.StarWord Q) : {h : E × Bool // Γ.ends h.1 h.2 ∈ Set.univ ∧
    Γ.ends h.1 h.2 ∉ {v | Γ.IsStarCenter Q v}} := ⟨h.1, trivial, h.2⟩
  let b (v : Γ.StarSet Q) : {v // v ∈ Set.univ ∧ v ∈ {v | Γ.IsStarCenter Q v}} :=
    ⟨v.1, trivial, v.2⟩
  have ha : Bijective a := ⟨fun _ _ h => by have h' := congrArg Subtype.val h; exact Subtype.ext h',
    fun h => ⟨⟨h.1, h.2.2⟩, rfl⟩⟩
  have hb : Bijective b := ⟨fun _ _ h => by have h' := congrArg Subtype.val h; exact Subtype.ext h',
    fun v => ⟨⟨v.1, v.2.2⟩, rfl⟩⟩
  have h (x : (E × Bool) × Bool) : (piecePlacement (fun h : E × Bool => Γ.ends h.1 h.2)
      {v | Γ.IsStarCenter Q v} Set.univ).place x = some ((Γ.starEnd Q x.1 x.2).mapPart a b) := by
    by_cases hc : Γ.IsStarCenter Q (Γ.ends x.1.1 x.1.2)
    · rw [starEnd_of_isStarCenter hc]
      exact piecePlacement_place_set trivial hc
    · rw [starEnd_of_not_isStarCenter hc]
      exact piecePlacement_place_word trivial hc
  exact EndPlacement.nonempty_partModule_iso I F (ε₁ := Γ.starPlacement Q)
    ⟨ha.1, hb.1, fun {x _} hy => (h x).trans (congrArg _ (congrArg _ (Option.some_injective _ hy))),
      fun hx => by cases hx⟩ ha hb fun x hx => by cases hx

omit [Finite V] in
/-- **The cone datum of a vertex of degree at least three** in the star subdivision, for a half-edge
`h` at this vertex. -/
theorem isStarDatum_vertexDatum (h : E × Bool) (h3 : 3 ≤ Γ.degree (Γ.ends h.1 h.2)) :
    IsStarDatum (fun h : E × Bool => Γ.ends h.1 h.2) (Γ.ends h.1 h.2)
      (Γ.starSubdivision.vertexDatum (h, false)) where
  three_le := h3
  ends_eq := by
    ext ⟨x, b⟩
    cases b
    · exact Sum.inl_injective.eq_iff.trans (and_iff_left rfl).symm
    · exact iff_of_false (fun h => by cases h) fun h => by cases h.2
  exists_base := ⟨(h, false), fun _ => rfl, fun x hx hx' =>
    ⟨⟨⟨x, hx⟩, fun h => hx' (congrArg Subtype.val h)⟩, rfl⟩⟩

variable {w : V → ConeDatum ((E × Bool) × Bool)} {L : List V} (hL : ∀ v, v ∈ L ↔ 3 ≤ Γ.degree v)
  (hw : ∀ v ∈ L, IsStarDatum (fun h : E × Bool => Γ.ends h.1 h.2) v (w v)) (hn : L.Nodup)
include hL hw hn

/-- **The auxiliary modules with the types `A` and `S`** are the modules of tuples for the stars
with multisets at the vertices outside `Q`, where the letters at the inner ends at these vertices
act as zero. Here `Q` contains the vertices with the type `A`. -/
theorem nonempty_auxFunctor_iso_starPlacement {t : V → StarType} {Q : Set V}
    (ht : ∀ v ∈ L, t v = .words ∧ v ∈ Q ∨ t v = .sets ∧ v ∉ Q) :
    Nonempty ((auxFunctor (fun h : E × Bool => Γ.ends h.1 h.2) I w F t L).obj (Γ.leafWords I F) ≅
      (killEnds (Γ.starInnerEnds Q)).obj ((Γ.starPlacement Q).partModule I F)) := by
  obtain ⟨e⟩ := nonempty_auxFunctor_iso (I := I) (F := F) (R := {v | Γ.IsStarCenter Q v})
    (U := {v | ¬3 ≤ Γ.degree v}) (fun v hv h => hv h.2) hw hn (fun v hv h => h ((hL v).1 hv))
    fun v hv => (ht v hv).imp (fun h => ⟨h.1, fun h' => h'.1 h.2⟩) fun h => ⟨h.1, h.2, (hL v).1 hv⟩
  obtain ⟨e'⟩ := nonempty_starPlacement_iso (Γ := Γ) (I := I) (F := F) Q
  have h1 : {v | v ∈ L} ∪ {v | ¬3 ≤ Γ.degree v} = Set.univ := Set.eq_univ_of_forall fun v =>
    (em (3 ≤ Γ.degree v)).imp (hL v).2 id
  have h2 : {x : (E × Bool) × Bool | Γ.ends x.1.1 x.1.2 ∈ L ∧
      Γ.ends x.1.1 x.1.2 ∈ {v | Γ.IsStarCenter Q v} ∧ x.2 = false} = Γ.starInnerEnds Q :=
    Set.ext fun x => and_iff_right_of_imp fun h => (hL _).2 h.1.2
  rw [h1, h2] at e
  exact ⟨e ≪≫ (killEnds _).mapIso e'⟩

/-- The auxiliary modules with the types `A` and `S` have finite dimensions. -/
theorem finiteDimensional_auxFunctor {t : V → StarType}
    (ht : ∀ v ∈ L, t v = .words ∨ t v = .sets) (c : LetterContent ((E × Bool) × Bool) I) :
    FiniteDimensional F (((auxFunctor (fun h : E × Bool => Γ.ends h.1 h.2) I w F t L).obj
      (Γ.leafWords I F)).obj c) := by
  obtain ⟨e⟩ := nonempty_auxFunctor_iso_starPlacement (I := I) (F := F) (Q := {v | t v = .words})
    hL hw hn fun v hv => (ht v hv).imp (fun h => ⟨h, h⟩) fun h => ⟨h, by simp [h]⟩
  have : FiniteDimensional F (((killEnds (Γ.starInnerEnds {v | t v = .words})).obj
      ((Γ.starPlacement {v | t v = .words}).partModule I F)).obj c) :=
    inferInstanceAs (FiniteDimensional F (((Γ.starPlacement _).partModule I F).obj c))
  exact Module.Finite.equiv (e.app c).toLinearEquiv.symm

/-- **The dimensions of `Tor_p`** of the auxiliary modules with the types `A` and `S`, for cones
whose ends are not among the inner ends at the vertices with the type `S`. -/
theorem letterDim_coneTor_auxFunctor {t : V → StarType} {Q : Set V}
    (ht : ∀ v ∈ L, t v = .words ∧ v ∈ Q ∨ t v = .sets ∧ v ∉ Q)
    {l : List (ConeDatum ((E × Bool) × Bool))} (hl : ∀ x ∈ l, Disjoint x.ends (Γ.starInnerEnds Q))
    (p : ℕ) (c : LetterContent ((E × Bool) × Bool) I) :
    letterDim ((coneTor l p).obj ((auxFunctor (fun h : E × Bool => Γ.ends h.1 h.2) I w F t L).obj
      (Γ.leafWords I F))) c =
        letterDim ((coneTor l p).obj ((Γ.starPlacement Q).partModule I F)) c := by
  obtain ⟨e⟩ := nonempty_auxFunctor_iso_starPlacement (I := I) (F := F) hL hw hn ht
  exact letterDim_congr ((coneTor l p).mapIso e ≪≫ coneTorKillIso hl p _) c

/-- **The module of all families of words** is the auxiliary module with the type `A` everywhere. -/
theorem nonempty_edgeWordModule_iso : Nonempty (edgeWordModule (E × Bool) I F ≅
    (auxFunctor (fun h : E × Bool => Γ.ends h.1 h.2) I w F (fun _ => .words) L).obj
      (Γ.leafWords I F)) := by
  obtain ⟨e⟩ := nonempty_auxFunctor_iso (I := I) (F := F) (R := ∅) (t := fun _ => .words)
    (U := {v | ¬3 ≤ Γ.degree v}) (fun v _ h => h) hw hn (fun v hv h => h ((hL v).1 hv))
    fun v _ => .inl ⟨rfl, id⟩
  have h1 : {v | v ∈ L} ∪ {v | ¬3 ≤ Γ.degree v} = Set.univ := Set.eq_univ_of_forall fun v =>
    (em (3 ≤ Γ.degree v)).imp (hL v).2 id
  have h2 : {x : (E × Bool) × Bool | Γ.ends x.1.1 x.1.2 ∈ L ∧
      Γ.ends x.1.1 x.1.2 ∈ (∅ : Set V) ∧ x.2 = false} = ∅ := by simp
  rw [h1, h2] at e
  exact ⟨(nonempty_edgeWordModule_iso_piece (f := fun h : E × Bool => Γ.ends h.1 h.2)).some ≪≫
    (e ≪≫ killEmptyIso _).symm⟩

/-- **The homology of the iterated cone for a graph**, Lemma 6.4 of arXiv:2510.00201: the homology
of the iterated cone over the vertices of degree at least three, of the module of the families of
words for the half-edges, is a direct sum of auxiliary modules. -/
theorem nonempty_homology_iteratedCone_edgeWordModule_iso
    [HasFiniteBiproducts (LetterModule ((E × Bool) × Bool) I F)] (q : ℕ) :
    Nonempty (((iteratedCone (L.map w)).obj ((ChainComplex.single₀ _).obj
      (edgeWordModule (E × Bool) I F))).homology q ≅
        ⨁ fun S : L.toFinset.powersetCard q => (auxFunctor (fun h : E × Bool => Γ.ends h.1 h.2)
          I w F (kernelType S.1) L).obj (Γ.leafWords I F)) := by
  obtain ⟨e⟩ := nonempty_edgeWordModule_iso (I := I) (F := F) hL hw hn
  obtain ⟨e'⟩ := nonempty_homology_iteratedCone_iso (F := F) (Γ.leafWords I F) hw hn q
  exact ⟨(coneTor (L.map w) q).mapIso e ≪≫ e'⟩

end TopComb.Multigraph
