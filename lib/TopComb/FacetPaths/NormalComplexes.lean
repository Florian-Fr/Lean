module

public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import TopComb.FacetPaths.CombinatorialSegments
public import TopComb.Rigidity.Pseudomanifold

/-!
# The Hirsch bound for normal flag complexes

Let `K` be a pure simplicial complex of dimension `n`. Its *dual graph* has the facets of `K` as
vertices, and two facets are adjacent if they have a common face of dimension `n - 1`. The complex
is *normal* if for each face, the empty face included, the facets that contain this face span a
connected subgraph of the dual graph.

* `TopComb.FacetPaths.isNormalComplex_iff`: a pure complex is normal if and only if the links of all
  faces of codimension at least two are connected.
* `TopComb.FacetPaths.HasNonRevisitingPaths`: any two facets are joined by a path in the dual graph
  such that for each vertex `v` the facets on the path that contain `v` are consecutive.
* `TopComb.FacetPaths.IsNormalComplex.hasNonRevisitingPaths`: **normal flag complexes have the
  non-revisiting path property** (K. A. Adiprasito, B. Benedetti).
* `TopComb.FacetPaths.HasNonRevisitingPaths.ediam_dualGraph_le` and
  `TopComb.FacetPaths.IsNormalComplex.ediam_dualGraph_le`: if `K` has `N` vertices, then the
  diameter of the dual graph is at most `N - (n + 1)`, the **Hirsch bound**.

## References

* K. A. Adiprasito, B. Benedetti, *The Hirsch conjecture holds for normal flag complexes*,
  arXiv:1303.3598.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.Pseudomanifold

namespace TopComb.FacetPaths

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- The **dual graph** of a complex of dimension `n`: the vertices are the faces of dimension `n`,
and two of them are adjacent if they have exactly `n` common vertices. -/
def dualGraph (K : PreAbstractSimplicialComplex ι) (n : ℕ) :
    SimpleGraph {s : Finset ι // s ∈ K ∧ s.card = n + 1} where
  Adj A B := (A.1 ∩ B.1).card = n
  symm := ⟨fun A B h => by rwa [inter_comm] at h⟩
  loopless := ⟨fun A h => by
    rw [inter_self, A.2.2] at h
    omega⟩

theorem dualGraph_adj {A B : {s : Finset ι // s ∈ K ∧ s.card = n + 1}} :
    (dualGraph K n).Adj A B ↔ (A.1 ∩ B.1).card = n := Iff.rfl

/-- A pure complex of dimension `n` is **normal** if for each face `σ`, the empty face included, any
two facets that contain `σ` are joined by a path of facets that contain `σ` (Section 1.2 of
arXiv:1303.3598). -/
def IsNormalComplex (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  K.IsPure n ∧ ∀ σ ∈ augFaces K, ((dualGraph K n).induce {A | σ ⊆ A.1}).Preconnected

/-- The **non-revisiting path property**: any two facets are joined by a path in the dual graph such
that for each vertex `v` the facets on the path that contain `v` are consecutive. -/
def HasNonRevisitingPaths (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∀ X Y : {s : Finset ι // s ∈ K ∧ s.card = n + 1}, ∃ p : (dualGraph K n).Walk X Y,
    ∀ v i j k, i ≤ j → j ≤ k → k ≤ p.length → v ∈ (p.getVert i).1 → v ∈ (p.getVert k).1 →
      v ∈ (p.getVert j).1

/-! ### Links in normal complexes -/

omit [DecidableEq ι] in
/-- Each face of a pure complex, and the empty face, lies in a facet. -/
theorem exists_facet_of_mem_augFaces (hK : K.IsPure n) (hne : K ≠ ⊥) {σ : Finset ι}
    (hσ : σ ∈ augFaces K) : ∃ A : {s : Finset ι // s ∈ K ∧ s.card = n + 1}, σ ⊆ A.1 := by
  rcases hσ with rfl | hσ
  · obtain ⟨x, hx⟩ := exists_singleton_mem_of_ne_bot hne
    obtain ⟨t, ht, -, hc⟩ := isPure_iff.mp hK _ hx
    exact ⟨⟨t, ht, hc⟩, empty_subset _⟩
  · obtain ⟨t, ht, hst, hc⟩ := isPure_iff.mp hK _ hσ
    exact ⟨⟨t, ht, hc⟩, hst⟩

theorem insert_mem_of_subset {σ A : Finset ι} {x : ι} (hA : A ∈ K) (hσ : σ ⊆ A) (hx : x ∈ A) :
    insert x σ ∈ K :=
  (K.isRelLowerSet_faces hA).2 (insert_subset hx hσ) (insert_nonempty x σ)

/-- In a normal complex, the vertices of the link of a face of codimension at least two are joined
by paths of edges in the link. -/
theorem IsNormalComplex.reflTransGen (hK : IsNormalComplex K n) {σ : Finset ι}
    (hσ : σ ∈ augFaces K) (hc : σ.card + 1 ≤ n) {x y : ι} (hx : x ∉ σ) (hy : y ∉ σ)
    (hxσ : insert x σ ∈ K) (hyσ : insert y σ ∈ K) :
    Relation.ReflTransGen (fun a b => a ∉ σ ∧ b ∉ σ ∧ insert a (insert b σ) ∈ K) x y := by
  obtain ⟨X, hX, hxX, hXc⟩ := isPure_iff.mp hK.1 _ hxσ
  obtain ⟨Y, hY, hyY, hYc⟩ := isPure_iff.mp hK.1 _ hyσ
  have h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hK.2 σ hσ
    ⟨⟨X, hX, hXc⟩, (subset_insert _ _).trans hxX⟩ ⟨⟨Y, hY, hYc⟩, (subset_insert _ _).trans hyY⟩)
  -- two vertices in one facet are joined by one edge
  have hstep : ∀ A ∈ K, σ ⊆ A → ∀ a ∈ A, ∀ b ∈ A, a ∉ σ → b ∉ σ →
      a ∉ σ ∧ b ∉ σ ∧ insert a (insert b σ) ∈ K := fun A hA hσA a ha b hb ha' hb' =>
    ⟨ha', hb', insert_mem_of_subset hA (insert_subset hb hσA) ha⟩
  have key : ∀ A : {A : {s : Finset ι // s ∈ K ∧ s.card = n + 1} // σ ⊆ A.1},
      Relation.ReflTransGen ((dualGraph K n).induce {A | σ ⊆ A.1}).Adj
        ⟨⟨X, hX, hXc⟩, (subset_insert _ _).trans hxX⟩ A → ∀ a ∈ A.1.1, a ∉ σ →
      Relation.ReflTransGen (fun a b => a ∉ σ ∧ b ∉ σ ∧ insert a (insert b σ) ∈ K) x a := by
    intro A hA
    induction hA with
    | refl =>
      intro a ha ha'
      exact .single (hstep X hX ((subset_insert _ _).trans hxX) x (hxX (mem_insert_self _ _)) a ha
        hx ha')
    | @tail B D _ hBD ih =>
      intro a ha ha'
      have hBD' : (B.1.1 ∩ D.1.1).card = n := hBD
      obtain ⟨b, hb, hb'⟩ : ∃ b ∈ B.1.1 ∩ D.1.1, b ∉ σ := by
        by_contra! hall
        have := card_le_card (show B.1.1 ∩ D.1.1 ⊆ σ from hall)
        omega
      have hb1 := mem_inter.mp hb
      exact (ih b hb1.1 hb').tail (hstep D.1.1 D.1.2.1 D.2 b hb1.2 a ha hb' ha')
  exact key _ h y (hyY (mem_insert_self _ _)) hy

/-- **Normal complexes and links.** A pure complex of dimension `n` is normal if and only if the
links of all faces of codimension at least two, that is, with at most `n - 1` vertices, are
connected. -/
theorem isNormalComplex_iff (hne : K ≠ ⊥) : IsNormalComplex K n ↔ K.IsPure n ∧
    ∀ σ ∈ augFaces K, σ.card + 1 ≤ n → IsConnectedComplex (link K σ) := by
  have hmem : ∀ {σ : Finset ι} {x : ι}, {x} ∈ link K σ ↔ x ∉ σ ∧ insert x σ ∈ K := by
    intro σ x
    rw [mem_link_nonempty, singleton_union, disjoint_singleton_left]
    simp
  have hedge : ∀ {σ : Finset ι} {a b : ι}, {a, b} ∈ link K σ ↔
      a ∉ σ ∧ b ∉ σ ∧ insert a (insert b σ) ∈ K := by
    intro σ a b
    rw [mem_link_nonempty, insert_union, singleton_union, disjoint_insert_left,
      disjoint_singleton_left]
    simp [and_assoc]
  constructor
  · refine fun hK => ⟨hK.1, fun σ hσ hc => ⟨?_, fun x y hx hy => ?_⟩⟩
    · obtain ⟨A, hA⟩ := exists_facet_of_mem_augFaces hK.1 hne hσ
      obtain ⟨x, hx, hxσ⟩ : ∃ x ∈ A.1, x ∉ σ := by
        by_contra! hall
        have h1 := card_le_card (show A.1 ⊆ σ from hall)
        have h2 := A.2.2
        omega
      exact ⟨x, hmem.mpr ⟨hxσ, insert_mem_of_subset A.2.1 hA hx⟩⟩
    · obtain ⟨hx1, hx2⟩ := hmem.mp hx
      obtain ⟨hy1, hy2⟩ := hmem.mp hy
      exact Relation.ReflTransGen.mono (fun a b hab => hedge.mpr hab) _ _
        (hK.reflTransGen hσ hc hx1 hy1 hx2 hy2)
  · rintro ⟨hpure, hlink⟩
    refine ⟨hpure, ?_⟩
    -- induction on the codimension of the face
    have key : ∀ m, ∀ σ ∈ augFaces K, n + 1 = σ.card + m →
        ((dualGraph K n).induce {A | σ ⊆ A.1}).Preconnected := by
      intro m
      induction m with
      | zero =>
        intro σ _ hm X Y
        have h1 : X = Y := Subtype.ext (Subtype.ext
          ((eq_of_subset_of_card_le X.2 (by rw [X.1.2.2, hm]; rfl)).symm.trans
            (eq_of_subset_of_card_le Y.2 (by rw [Y.1.2.2, hm]; rfl))))
        exact h1 ▸ .refl _
      | succ m ih =>
        intro σ hσ hm X Y
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · -- the facets that contain a face of codimension one are pairwise adjacent
          by_cases hXY : X = Y
          · exact hXY ▸ .refl _
          refine SimpleGraph.Adj.reachable (?_ : (X.1.1 ∩ Y.1.1).card = n)
          have h1 := card_le_card (subset_inter X.2 Y.2)
          have h2 : X.1.1 ≠ Y.1.1 := fun h => hXY (Subtype.ext (Subtype.ext h))
          have h3 := card_lt_card (inter_subset_left.ssubset_of_ne fun h =>
            h2 (eq_of_subset_of_card_le (inter_eq_left.mp h) (by rw [X.1.2.2, Y.1.2.2])))
          rw [X.1.2.2] at h3
          omega
        obtain ⟨x, hx, hxσ⟩ : ∃ x ∈ X.1.1, x ∉ σ := by
          by_contra! hall
          have h1 := card_le_card (show X.1.1 ⊆ σ from hall)
          have h2 := X.1.2.2
          omega
        obtain ⟨y, hy, hyσ⟩ : ∃ y ∈ Y.1.1, y ∉ σ := by
          by_contra! hall
          have h1 := card_le_card (show Y.1.1 ⊆ σ from hall)
          have h2 := Y.1.2.2
          omega
        have hxK := insert_mem_of_subset X.1.2.1 X.2 hx
        have hyK := insert_mem_of_subset Y.1.2.1 Y.2 hy
        have hpath := (hlink σ hσ (by omega)).2 x y (hmem.mpr ⟨hxσ, hxK⟩) (hmem.mpr ⟨hyσ, hyK⟩)
        -- facets that contain `σ` and a common further vertex
        have hstar : ∀ a, a ∉ σ → insert a σ ∈ K →
            ∀ A B : {A : {s : Finset ι // s ∈ K ∧ s.card = n + 1} | σ ⊆ A.1}, a ∈ A.1.1 →
              a ∈ B.1.1 → ((dualGraph K n).induce {A | σ ⊆ A.1}).Reachable A B := by
          intro a ha haK A B hA hB
          have h := ih (insert a σ) (.inr haK) (by rw [card_insert_of_notMem ha]; omega)
            ⟨A.1, insert_subset hA A.2⟩ ⟨B.1, insert_subset hB B.2⟩
          exact h.map (SimpleGraph.induceHomOfLE (dualGraph K n)
            (show {A | insert a σ ⊆ A.1} ≤ {A | σ ⊆ A.1} from
              fun A hA => (subset_insert _ _).trans hA)).toHom
        have hall : ∀ a, Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ link K σ) x a →
            a ∉ σ → insert a σ ∈ K →
            ∀ A : {A : {s : Finset ι // s ∈ K ∧ s.card = n + 1} | σ ⊆ A.1}, a ∈ A.1.1 →
              ((dualGraph K n).induce {A | σ ⊆ A.1}).Reachable X A := by
          intro a ha
          induction ha with
          | refl => exact fun h1 h2 A hA => hstar x h1 h2 X A hx hA
          | @tail a b _ hab ih' =>
            intro h1 h2 A hA
            obtain ⟨ha, -, habK⟩ := hedge.mp hab
            obtain ⟨D, hD, hsub, hDc⟩ := isPure_iff.mp hpure _ habK
            have hσD : σ ⊆ D := ((subset_insert _ _).trans (subset_insert _ _)).trans hsub
            have haD : a ∈ D := hsub (mem_insert_self _ _)
            have hbD : b ∈ D := hsub (mem_insert_of_mem (mem_insert_self _ _))
            exact (ih' ha (insert_mem_of_subset hD hσD haD) ⟨⟨D, hD, hDc⟩, hσD⟩ haD).trans
              (hstar b h1 h2 ⟨⟨D, hD, hDc⟩, hσD⟩ A hbD hA)
        exact hall y hpath hyσ hyK Y hy
    intro σ hσ
    obtain ⟨A, hA⟩ := exists_facet_of_mem_augFaces hpure hne hσ
    have h := card_le_card hA
    rw [A.2.2] at h
    exact key (n + 1 - σ.card) σ hσ (by omega)

/-! ### Flag complexes -/

/-- The faces of a normal flag complex, with the empty face, satisfy the conditions of
`TopComb.FacetPaths.IsFlagFamily`. -/
theorem IsNormalComplex.isFlagFamily (hK : IsNormalComplex K n) (hflag : K.IsFlag) (hne : K ≠ ⊥) :
    IsFlagFamily (augFaces K) (n + 1) where
  down s hs t hts := by
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact empty_mem_augFaces
    · rcases hs with rfl | hs
      · exact absurd (subset_empty.mp hts) ht.ne_empty
      · exact .inr ((K.isRelLowerSet_faces hs).2 hts ht)
  exists_facet s hs := by
    obtain ⟨A, hA⟩ := exists_facet_of_mem_augFaces hK.1 hne hs
    exact ⟨A.1, .inr A.2.1, hA, A.2.2⟩
  flag W hW := by
    rcases W.eq_empty_or_nonempty with rfl | hW0
    · exact empty_mem_augFaces
    have hpair : ∀ u ∈ W, ∀ v ∈ W, {u, v} ∈ K := fun u hu v hv =>
      (hW u hu v hv).resolve_left (insert_ne_empty _ _)
    refine .inr (isFlag_iff.mp hflag hW0 fun t ht htW hc => ?_)
    obtain ⟨a, ha⟩ := ht
    rcases (t.erase a).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
    · have h1 : t = {a, a} := by rw [← insert_erase ha, h0]; simp
      exact h1 ▸ hpair a (htW ha) a (htW ha)
    · have h1 : t.erase a = {b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
        (by rw [card_erase_of_mem ha, card_singleton]; omega)).symm
      rw [← insert_erase ha, h1]
      exact hpair a (htW ha) b (htW (mem_of_mem_erase hb))
  connected σ hσ hc x y hx hy hxσ hyσ :=
    Relation.ReflTransGen.mono (fun a b hab => ⟨hab.1, hab.2.1, .inr hab.2.2⟩) _ _
      (hK.reflTransGen hσ (by omega) hx hy (hxσ.resolve_left (insert_ne_empty _ _))
        (hyσ.resolve_left (insert_ne_empty _ _)))

/-- A walk of finite sets between facets of `K` is a walk in the dual graph. -/
theorem exists_dualGraph_walk : ∀ {A B : Finset ι}
    (p : (facetPathGraph (augFaces K) (n + 1)).Walk A B) (hA : A ∈ K ∧ A.card = n + 1)
    (hB : B ∈ K ∧ B.card = n + 1), ∃ q : (dualGraph K n).Walk ⟨A, hA⟩ ⟨B, hB⟩,
      q.length = p.length ∧ ∀ i, (q.getVert i).1 = p.getVert i := by
  intro A B p
  induction p with
  | nil => exact fun hA hB => ⟨.nil, rfl, fun i => by simp⟩
  | @cons A D B h p ih =>
    intro hA hB
    obtain ⟨-, hD, hc⟩ := facetPathGraph_adj.mp h
    have hD' : D ∈ K ∧ D.card = n + 1 := by
      refine ⟨hD.1.resolve_left fun h0 => ?_, hD.2⟩
      have := hD.2
      rw [h0, card_empty] at this
      omega
    obtain ⟨q, hq, hq'⟩ := ih hD' hB
    refine ⟨.cons (dualGraph_adj.mpr (Nat.succ_injective hc)) q, by simp [hq], fun i => ?_⟩
    cases i with
    | zero => simp
    | succ i => simpa using hq' i

/-- **Normal flag complexes have the non-revisiting path property** (K. A. Adiprasito, B. Benedetti,
Theorem 1.4 of arXiv:1303.3598). Let `K` be a normal flag complex of dimension `n`. Then any two
facets are joined by a path in the dual graph such that for each vertex `v` the facets on the path
that contain `v` are consecutive. The complex may be infinite. -/
theorem IsNormalComplex.hasNonRevisitingPaths (hK : IsNormalComplex K n) (hflag : K.IsFlag) :
    HasNonRevisitingPaths K n := by
  intro X Y
  have hne : K ≠ ⊥ := by
    rintro rfl
    exact X.2.1
  obtain ⟨p, hp⟩ := (hK.isFlagFamily hflag hne).exists_isNonRevisiting X.1 (.inr X.2.1) Y.1
    (.inr Y.2.1) X.2.2 Y.2.2
  obtain ⟨q, hq, hq'⟩ := exists_dualGraph_walk p X.2 Y.2
  refine ⟨q, fun v i j k hij hjk hk hi hk' => ?_⟩
  rw [hq'] at hi hk' ⊢
  exact hp v i j k hij hjk (hq ▸ hk) hi hk'

/-! ### The Hirsch bound -/

/-- **The non-revisiting path property implies the Hirsch bound** (Lemma 1.15 of arXiv:1303.3598).
Let `K` be a finite complex with `N` vertices such that any two faces of dimension `n` are joined by
a non-revisiting path. Then the diameter of the dual graph is at most `N - (n + 1)`. -/
theorem HasNonRevisitingPaths.ediam_dualGraph_le (hK : HasNonRevisitingPaths K n)
    (hfin : K.faces.Finite) :
    (dualGraph K n).ediam ≤ (((Rigidity.vertices K).ncard - (n + 1) : ℕ) : ℕ∞) := by
  refine SimpleGraph.ediam_le_iff.mpr fun X Y => ?_
  obtain ⟨p, hp⟩ := hK X Y
  refine (SimpleGraph.edist_le p).trans (Nat.cast_le.mpr ?_)
  let f : dualGraph K n →g facetPathGraph K.faces (n + 1) :=
    { toFun := Subtype.val
      map_rel' := fun {A B} h => facetPathGraph_adj.mpr
        ⟨A.2, B.2, congrArg (· + 1) (dualGraph_adj.mp h)⟩ }
  have hq : IsNonRevisiting (p.map f) := by
    intro v i j k hij hjk hk hi hk'
    rw [SimpleGraph.Walk.length_map] at hk
    rw [SimpleGraph.Walk.getVert_map] at hi hk' ⊢
    exact hp v i j k hij hjk hk hi hk'
  have hV := Rigidity.finite_vertices hfin
  have h := hq.length_add_le X.2.2 (V := hV.toFinset) fun A hA v hv => hV.mem_toFinset.mpr
    (Rigidity.mem_vertices.mpr ((K.isRelLowerSet_faces (mem_of_mem_support (p.map f) Y.2 A hA).1).2
      (singleton_subset_iff.mpr hv) (singleton_nonempty v)))
  rw [SimpleGraph.Walk.length_map, ← Set.ncard_eq_toFinset_card _ hV] at h
  omega

/-- **The Hirsch bound for normal flag complexes** (K. A. Adiprasito, B. Benedetti, Theorem 1.4 of
arXiv:1303.3598). Let `K` be a finite normal flag complex of dimension `n` with `N` vertices. Then
the diameter of the dual graph is at most `N - (n + 1)`. -/
theorem IsNormalComplex.ediam_dualGraph_le (hK : IsNormalComplex K n) (hflag : K.IsFlag)
    (hfin : K.faces.Finite) :
    (dualGraph K n).ediam ≤ (((Rigidity.vertices K).ncard - (n + 1) : ℕ) : ℕ∞) :=
  (hK.hasNonRevisitingPaths hflag).ediam_dualGraph_le hfin

end TopComb.FacetPaths
