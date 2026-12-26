module

public import TopComb.Polytopes.UpFaces
public import TopComb.Polytopes.StringSystem
public import TopComb.Polytopes.Eulerian

/-!
# Cellular strings on a polytope

Let `P` be a polytope and `f` a linear functional that is not constant on any edge of `P`. A
**cellular string** on `P` is a sequence of faces `F₁, …, F_k` of dimension at least one such that
`F₁` contains the minimum of `f` on `P`, `F_k` contains the maximum, and `F_i` and `F_{i+1}` have a
point in common that is the maximum of `f` on `F_i` and the minimum on `F_{i+1}`. The strings of
edges are the monotone paths. The strings are ordered by refinement: `σ ≤ τ` if every face of `σ` is
contained in a face of `τ`; the largest string is `(P)`.

* `TopComb.Polytopes.IsCellularString`, `TopComb.Polytopes.CellularString`: the strings and their
  poset.
* `TopComb.Polytopes.nonempty_homotopyEquiv_sphere_cellularString`: **the theorem of Billera, Kapranov
  and Sturmfels**: for a polytope of dimension `d + 2` the poset of the strings other than `(P)` is
  homotopy equivalent to the sphere of dimension `d`.

The proof maps a string to its first face. By Quillen's fiber lemma this is a homotopy equivalence to
the poset of the proper faces of `P` that contain the minimal vertex `v` and are not equal to `{v}`,
that is, to the boundary of the vertex figure. The needed contractible fibers are given by
`TopComb.Polytopes.contractibleSpace_upFace`.

## References

* L. J. Billera, M. M. Kapranov, B. Sturmfels, *Cellular strings on polytopes*, 1994.
* A. Björner, *Essential chains and homotopy type of posets*, 1981.
-/

@[expose] public section

open Set Convex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {f : E →ₗ[ℝ] ℝ}

/-- The list `F₁, …, F_k` is a **cellular string** on `P` with respect to `f`: the `F_i` are faces of
`P` with more than one point, `F₁` contains a minimum of `f` on `P`, `F_k` contains a maximum, and
`F_i` and `F_{i+1}` have a common point that is a maximum on `F_i` and a minimum on `F_{i+1}`. -/
structure IsCellularString (P : Set E) (f : E →ₗ[ℝ] ℝ) (l : List (Set E)) : Prop where
  ne_nil : l ≠ []
  isFace : ∀ F ∈ l, IsFace P F
  nontrivial : ∀ F ∈ l, F.Nontrivial
  exists_min : ∃ v ∈ l.head ne_nil, IsMinOn f P v
  isChain : l.IsChain fun F G => ∃ v ∈ F ∩ G, IsMaxOn f F v ∧ IsMinOn f G v
  exists_max : ∃ v ∈ l.getLast ne_nil, IsMaxOn f P v

/-! ### The minimum and the maximum on a face -/

/-- The vertices of `P`, ordered by the value of `f`: `u ≤ v` if `u = v` or `f u < f v`. -/
def ValueOrder (P : Set E) (_ : E →ₗ[ℝ] ℝ) : Type _ := P.extremePoints ℝ

instance : PartialOrder (ValueOrder P f) where
  le u v := u = v ∨ f u.1 < f v.1
  le_refl _ := Or.inl rfl
  le_trans u v w := by
    rintro (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr (h.trans h')
  le_antisymm u v := by
    rintro (rfl | h) (h' | h')
    · rfl
    · rfl
    · exact h'.symm
    · exact absurd (h.trans h') (lt_irrefl _)

theorem ValueOrder.lt_iff {u v : ValueOrder P f} : u < v ↔ f u.1 < f v.1 := by
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact absurd le_rfl h'
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | h')
    · exact lt_irrefl _ h
    · exact lt_irrefl _ (h.trans h')

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem IsGeneric.neg (hf : IsGeneric P f) : IsGeneric P (-f) := fun u v hv h =>
  hf u v hv (neg_injective h)

/-- A generic functional has a unique minimum on every face; it is a vertex. -/
theorem IsGeneric.exists_min (hP : IsPolytope P) (hf : IsGeneric P f) {F : Set E} (hF : IsFace P F)
    (hne : F.Nonempty) :
    ∃ v ∈ P.extremePoints ℝ, v ∈ F ∧ ∀ x ∈ F, x ≠ v → f v < f x := by
  have hFP := hP.of_isFace hF
  obtain ⟨v, hv, hmin⟩ := exists_vertex_max hFP hne (-f.toContinuousLinearMap)
  have hmin' : ∀ x ∈ F, f v ≤ f x := fun x hx => neg_le_neg_iff.1 (hmin x hx)
  refine ⟨v, ((mem_extremePoints_face hF).1 hv).1, hv.1, fun x hx hxv => ?_⟩
  refine lt_of_le_of_ne (hmin' x hx) fun h => hxv ?_
  -- the face of `F` where `f` is minimal has one point
  have hG : IsFace F {x ∈ F | f x ≤ f v} := by
    intro _
    refine ⟨-f.toContinuousLinearMap, Set.ext fun y => and_congr_right fun hy => ⟨fun h z hz => ?_,
      fun h => neg_le_neg_iff.1 (h v hv.1)⟩⟩
    exact neg_le_neg (h.trans (hmin' z hz))
  by_contra hxv
  obtain ⟨y, hy, hlt⟩ := exists_lt_of_ne_singleton hFP (hf.face hP hF) hv hG ⟨hv.1, le_rfl⟩
    (fun h1 => hxv (by
      have h2 : x ∈ {x ∈ F | f x ≤ f v} := ⟨hx, h.ge⟩
      rw [h1] at h2
      exact h2)) fun y hy => hmin' y hy.1
  exact hlt.not_ge hy.2

theorem IsGeneric.exists_max (hP : IsPolytope P) (hf : IsGeneric P f) {F : Set E} (hF : IsFace P F)
    (hne : F.Nonempty) :
    ∃ v ∈ P.extremePoints ℝ, v ∈ F ∧ ∀ x ∈ F, x ≠ v → f x < f v := by
  obtain ⟨v, hv, hvF, h⟩ := hf.neg.exists_min hP hF hne
  exact ⟨v, hv, hvF, fun x hx hxv => neg_lt_neg_iff.1 (h x hx hxv)⟩

/-- The faces of `P` with more than one point. -/
abbrev Cell (P : Set E) : Type _ := {F : FaceLattice P // F.1.Nontrivial}

/-- The vertex of a face where the generic functional `f` is minimal. -/
noncomputable def minVertex (hP : IsPolytope P) (hf : IsGeneric P f) (F : Cell P) :
    ValueOrder P f :=
  ⟨(hf.exists_min hP F.1.2 F.2.nonempty).choose,
    (hf.exists_min hP F.1.2 F.2.nonempty).choose_spec.1⟩

/-- The vertex of a face where the generic functional `f` is maximal. -/
noncomputable def maxVertex (hP : IsPolytope P) (hf : IsGeneric P f) (F : Cell P) :
    ValueOrder P f :=
  ⟨(hf.exists_max hP F.1.2 F.2.nonempty).choose,
    (hf.exists_max hP F.1.2 F.2.nonempty).choose_spec.1⟩

variable (hP : IsPolytope P) (hf : IsGeneric P f)

theorem minVertex_mem (F : Cell P) : (minVertex hP hf F).1 ∈ F.1.1 :=
  (hf.exists_min hP F.1.2 F.2.nonempty).choose_spec.2.1

theorem maxVertex_mem (F : Cell P) : (maxVertex hP hf F).1 ∈ F.1.1 :=
  (hf.exists_max hP F.1.2 F.2.nonempty).choose_spec.2.1

theorem minVertex_lt (F : Cell P) {x : E} (hx : x ∈ F.1.1) (hne : x ≠ (minVertex hP hf F).1) :
    f (minVertex hP hf F).1 < f x :=
  (hf.exists_min hP F.1.2 F.2.nonempty).choose_spec.2.2 x hx hne

theorem lt_maxVertex (F : Cell P) {x : E} (hx : x ∈ F.1.1) (hne : x ≠ (maxVertex hP hf F).1) :
    f x < f (maxVertex hP hf F).1 :=
  (hf.exists_max hP F.1.2 F.2.nonempty).choose_spec.2.2 x hx hne

theorem isMinOn_minVertex (F : Cell P) : IsMinOn f F.1.1 (minVertex hP hf F).1 := fun x hx => by
  by_cases h : x = (minVertex hP hf F).1
  · exact (congrArg f h).ge
  · exact (minVertex_lt hP hf F hx h).le

theorem isMaxOn_maxVertex (F : Cell P) : IsMaxOn f F.1.1 (maxVertex hP hf F).1 := fun x hx => by
  by_cases h : x = (maxVertex hP hf F).1
  · exact (congrArg f h).le
  · exact (lt_maxVertex hP hf F hx h).le

theorem mem_of_minVertex_eq {F : Cell P} {v : ValueOrder P f} (h : minVertex hP hf F = v) :
    v.1 ∈ F.1.1 ∧ IsMinOn f F.1.1 v.1 := by
  subst h
  exact ⟨minVertex_mem hP hf F, isMinOn_minVertex hP hf F⟩

theorem eq_minVertex {F : Cell P} {x : E} (hx : x ∈ F.1.1) (h : IsMinOn f F.1.1 x) :
    x = (minVertex hP hf F).1 := by
  by_contra hne
  exact (minVertex_lt hP hf F hx hne).not_ge (h (minVertex_mem hP hf F))

theorem eq_maxVertex {F : Cell P} {x : E} (hx : x ∈ F.1.1) (h : IsMaxOn f F.1.1 x) :
    x = (maxVertex hP hf F).1 := by
  by_contra hne
  exact (lt_maxVertex hP hf F hx hne).not_ge (h (maxVertex_mem hP hf F))

/-- The faces of `P` with more than one point, with their minimal and their maximal vertex. -/
noncomputable def faceStringSystem : StringSystem (Cell P) (ValueOrder P f) where
  bot := minVertex hP hf
  top := maxVertex hP hf
  bot_lt_top F := by
    rw [ValueOrder.lt_iff]
    obtain ⟨x, hx, hne⟩ := F.2.exists_ne (minVertex hP hf F).1
    exact (minVertex_lt hP hf F hx hne).trans_le (isMaxOn_maxVertex hP hf F hx)
  bot_le_bot {F G} h := by
    by_cases h' : (minVertex hP hf F).1 = (minVertex hP hf G).1
    · exact Or.inl (Subtype.ext h'.symm)
    · exact Or.inr (minVertex_lt hP hf G (h (minVertex_mem hP hf F)) h')
  top_le_top {F G} h := by
    by_cases h' : (maxVertex hP hf F).1 = (maxVertex hP hf G).1
    · exact Or.inl (Subtype.ext h')
    · exact Or.inr (lt_maxVertex hP hf G (h (maxVertex_mem hP hf F)) h')

/-- The cells of `G` whose minimal vertex is the maximal vertex of `y` are the faces of `G` above this
vertex. -/
theorem contractibleSpace_firstCell (y G : Cell P) (hy : y ≤ G)
    (hne : maxVertex hP hf y ≠ maxVertex hP hf G) :
    ContractibleSpace (orderComplex ((faceStringSystem hP hf).FirstCell G (maxVertex hP hf y)
      fun _ => True)).Realization := by
  set w := maxVertex hP hf y with hw
  have hwG : w.1 ∈ G.1.1 := hy (maxVertex_mem hP hf y)
  have hGP := hP.of_isFace G.1.2
  have h1 : f (minVertex hP hf y).1 < f w.1 :=
    ValueOrder.lt_iff.1 ((faceStringSystem hP hf).bot_lt_top y)
  have h2 : f w.1 < f (maxVertex hP hf G).1 :=
    lt_maxVertex hP hf G hwG fun h => hne (Subtype.ext h)
  have := contractibleSpace_upFace hGP (hf.face hP G.1.2)
    ((mem_extremePoints_face G.1.2).2 ⟨w.2, hwG⟩) ⟨_, hy (minVertex_mem hP hf y), h1⟩
    ⟨_, maxVertex_mem hP hf G, h2⟩
  refine contractibleSpace_of_orderIso ?_ this
  exact
    { toFun := fun F => ⟨⟨⟨F.1.1, G.1.2.trans hP F.1.2⟩, by
          by_contra hcon
          rw [not_nontrivial_iff] at hcon
          exact F.2.2.1 (hcon.eq_singleton_of_mem F.2.1)⟩, F.1.2.subset,
          Subtype.ext (eq_minVertex hP hf (F := ⟨⟨F.1.1, _⟩, _⟩) F.2.1 F.2.2.2).symm, trivial⟩
      invFun := fun F => ⟨⟨F.1.1.1, isFace_of_subset F.1.1.2 G.1.2 F.2.1⟩,
        (mem_of_minVertex_eq hP hf F.2.2.1).1, F.1.2.ne_singleton,
        (mem_of_minVertex_eq hP hf F.2.2.1).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

/-! ### Cellular strings as strings of cells -/

/-- The face `P` as a cell. -/
def topCell (h : P.Nontrivial) : Cell P := ⟨⊤, h⟩

theorem isString_iff (hn : P.Nontrivial) (l : List (Cell P)) (hl : l ≠ []) (w : ValueOrder P f) :
    (faceStringSystem hP hf).IsString w (maxVertex hP hf (topCell hn)) l ↔
      minVertex hP hf (l.head hl) = w ∧
      (l.map fun F => F.1.1).IsChain (fun F G => ∃ v ∈ F ∩ G, IsMaxOn f F v ∧ IsMinOn f G v) ∧
      maxVertex hP hf (l.getLast hl) = maxVertex hP hf (topCell hn) := by
  induction l generalizing w with
  | nil => exact absurd rfl hl
  | cons F l ih =>
    cases l with
    | nil => simp [faceStringSystem]
    | cons G l =>
      rw [StringSystem.isString_cons, ih (List.cons_ne_nil G l)]
      simp only [List.map_cons, List.isChain_cons_cons, List.head_cons,
        List.getLast_cons (List.cons_ne_nil G l)]
      refine and_congr_right fun _ => ?_
      have hiff : minVertex hP hf G = maxVertex hP hf F ↔
          ∃ v ∈ F.1.1 ∩ G.1.1, IsMaxOn f F.1.1 v ∧ IsMinOn f G.1.1 v := by
        constructor
        · intro h
          exact ⟨(maxVertex hP hf F).1, ⟨maxVertex_mem hP hf F, h ▸ minVertex_mem hP hf G⟩,
            isMaxOn_maxVertex hP hf F, h ▸ isMinOn_minVertex hP hf G⟩
        · rintro ⟨v, ⟨hvF, hvG⟩, h1, h2⟩
          exact Subtype.ext ((eq_minVertex hP hf hvG h2).symm.trans (eq_maxVertex hP hf hvF h1))
      rw [← and_assoc]
      exact and_congr_left fun _ => and_congr_left fun _ => hiff

theorem isCellularString_iff (hn : P.Nontrivial) (l : List (Cell P)) :
    (faceStringSystem hP hf).IsString (minVertex hP hf (topCell hn))
      (maxVertex hP hf (topCell hn)) l ↔ IsCellularString P f (l.map fun F => F.1.1) := by
  have hlt := (faceStringSystem hP hf).bot_lt_top (topCell hn)
  rcases eq_or_ne l [] with rfl | hl
  · exact ⟨fun h => absurd h hlt.ne, fun h => absurd rfl h.ne_nil⟩
  have hl' : (l.map fun F => F.1.1) ≠ [] := by simpa using hl
  have hmin : minVertex hP hf (l.head hl) = minVertex hP hf (topCell hn) ↔
      ∃ v ∈ (l.map fun F => F.1.1).head hl', IsMinOn f P v := by
    rw [List.head_map]
    constructor
    · intro h
      exact ⟨_, h ▸ minVertex_mem hP hf (l.head hl), isMinOn_minVertex hP hf (topCell hn)⟩
    · rintro ⟨v, hv, h⟩
      have hvP := (l.head hl).1.2.subset hv
      exact Subtype.ext ((eq_minVertex hP hf hv (h.of_subset (l.head hl).1.2.subset)).symm.trans
        (eq_minVertex hP hf (F := topCell hn) hvP h))
  have hmax : maxVertex hP hf (l.getLast hl) = maxVertex hP hf (topCell hn) ↔
      ∃ v ∈ (l.map fun F => F.1.1).getLast hl', IsMaxOn f P v := by
    rw [List.getLast_map]
    constructor
    · intro h
      exact ⟨_, h ▸ maxVertex_mem hP hf (l.getLast hl), isMaxOn_maxVertex hP hf (topCell hn)⟩
    · rintro ⟨v, hv, h⟩
      have hvP := (l.getLast hl).1.2.subset hv
      exact Subtype.ext ((eq_maxVertex hP hf hv (h.of_subset (l.getLast hl).1.2.subset)).symm.trans
        (eq_maxVertex hP hf (F := topCell hn) hvP h))
  rw [isString_iff hP hf hn l hl, hmin, hmax]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hl', fun F hF => ?_, fun F hF => ?_, h1, h2, h3⟩
    · obtain ⟨F, -, rfl⟩ := List.mem_map.1 hF
      exact F.1.2
    · obtain ⟨F, -, rfl⟩ := List.mem_map.1 hF
      exact F.2
  · exact fun h => ⟨h.exists_min, h.isChain, h.exists_max⟩

omit [FiniteDimensional ℝ E] in
theorem IsCellularString.exists_map {l : List (Set E)} (h : IsCellularString P f l) :
    ∃ l' : List (Cell P), (l'.map fun F => F.1.1) = l := by
  have h1 := h.isFace
  have h2 := h.nontrivial
  clear h
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons F l ih =>
    obtain ⟨l', rfl⟩ := ih (fun G hG => h1 G (List.mem_cons_of_mem F hG))
      fun G hG => h2 G (List.mem_cons_of_mem F hG)
    exact ⟨⟨⟨F, h1 F List.mem_cons_self⟩, h2 F List.mem_cons_self⟩ :: l', rfl⟩

omit [FiniteDimensional ℝ E] in
theorem refines_map {l l' : List (Cell P)} :
    StringSystem.Refines (l.map fun F => F.1.1) (l'.map fun F => F.1.1) ↔
      StringSystem.Refines l l' := by
  simp only [StringSystem.Refines, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, exists_exists_and_eq_and]
  rfl

omit [FiniteDimensional ℝ E] in
theorem IsCellularString.nontrivial_polytope {l : List (Set E)} (h : IsCellularString P f l) :
    P.Nontrivial :=
  (h.nontrivial _ (List.head_mem h.ne_nil)).mono (h.isFace _ (List.head_mem h.ne_nil)).subset

/-- **The poset of the cellular strings** on `P` with respect to a generic functional, ordered by
refinement: `σ ≤ τ` if every face of `σ` is contained in a face of `τ`. -/
def CellularString (_ : IsPolytope P) (_ : IsGeneric P f) : Type _ :=
  {l : List (Set E) // IsCellularString P f l}

instance : PartialOrder (CellularString hP hf) where
  le σ τ := ∀ F ∈ σ.1, ∃ G ∈ τ.1, F ⊆ G
  le_refl σ := StringSystem.Refines.refl σ.1
  le_trans _ _ _ h h' := StringSystem.Refines.trans h h'
  le_antisymm := by
    rintro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ h h'
    obtain ⟨l₁, rfl⟩ := h₁.exists_map
    obtain ⟨l₂, rfl⟩ := h₂.exists_map
    have hn := h₁.nontrivial_polytope
    have h3 := StringSystem.Refines.antisymm ((isCellularString_iff hP hf hn l₁).2 h₁)
      ((isCellularString_iff hP hf hn l₂).2 h₂) (refines_map.1 h) (refines_map.1 h')
    subst h3
    rfl

theorem CellularString.le_def {σ τ : CellularString hP hf} :
    σ ≤ τ ↔ ∀ F ∈ σ.1, ∃ G ∈ τ.1, F ⊆ G := Iff.rfl

/-- The strings other than `(P)`. -/
abbrev ProperCellularString : Type _ := {σ : CellularString hP hf // σ.1 ≠ [P]}

/-- The proper cellular strings as strings of cells. -/
noncomputable def properStringOrderIso (hn : P.Nontrivial) :
    {σ : (faceStringSystem hP hf).CellString (topCell hn) (minVertex hP hf (topCell hn)) //
      σ.1 ≠ [topCell hn]} ≃o ProperCellularString hP hf := by
  have hinj : Function.Injective fun F : Cell P => F.1.1 := fun F G h =>
    Subtype.ext (Subtype.ext h)
  let e : {σ : (faceStringSystem hP hf).CellString (topCell hn) (minVertex hP hf (topCell hn)) //
      σ.1 ≠ [topCell hn]} ↪o ProperCellularString hP hf :=
    OrderEmbedding.ofMapLEIff
      (fun σ => ⟨⟨σ.1.1.map fun F : Cell P => F.1.1, (isCellularString_iff hP hf hn _).1 σ.1.2.1⟩,
        fun h => σ.2 (hinj.list_map h)⟩)
      fun σ τ => refines_map (l := σ.1.1) (l' := τ.1.1)
  refine RelIso.ofSurjective e ?_
  rintro ⟨⟨l, hl⟩, hlP⟩
  obtain ⟨l, rfl⟩ := hl.exists_map
  exact ⟨⟨⟨l, (isCellularString_iff hP hf hn l).2 hl, fun F _ => F.1.2.subset⟩,
    fun h => hlP (congrArg (List.map fun F : Cell P => F.1.1) h)⟩, rfl⟩

/-- The proper faces of `P` above the minimal vertex. -/
noncomputable def firstCellOrderIso (hn : P.Nontrivial) :
    (faceStringSystem hP hf).FirstCell (topCell hn) (minVertex hP hf (topCell hn))
        (· ≠ topCell hn) ≃o
      Ioo (⟨{(minVertex hP hf (topCell hn)).1},
        (isFace_singleton_iff hP).2 (minVertex hP hf (topCell hn)).2⟩ : FaceLattice P) ⊤ where
  toFun F := ⟨F.1.1, lt_of_le_of_ne
      (singleton_subset_iff.2 (mem_of_minVertex_eq hP hf F.2.2.1).1)
      fun h => F.1.2.ne_singleton (congrArg Subtype.val h).symm,
    lt_of_le_of_ne F.1.1.2.subset fun h => F.2.2.2 (Subtype.ext h)⟩
  invFun F := ⟨⟨F.1, by
      by_contra hcon
      rw [not_nontrivial_iff] at hcon
      exact F.2.1.ne (Subtype.ext
        (hcon.eq_singleton_of_mem (F.2.1.le (mem_singleton _))).symm)⟩,
    F.1.2.subset, Subtype.ext (eq_minVertex hP hf (F := ⟨F.1, _⟩) (F.2.1.le (mem_singleton _))
      ((isMinOn_minVertex hP hf (topCell hn)).of_subset F.1.2.subset)).symm,
    fun h => F.2.2.ne (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

include hP hf in
/-- The proper cellular strings are homotopy equivalent to the proper part of the vertex figure at the
minimal vertex. -/
theorem nonempty_homotopyEquiv_Ioo_cellularString (hn : P.Nontrivial) :
    ∃ v : FaceLattice P, (∃ x ∈ P.extremePoints ℝ, v.1 = {x} ∧ IsMinOn f P x) ∧
      Nonempty ((orderComplex (ProperCellularString hP hf)).Realization ≃ₕ
        (orderComplex (Ioo v ⊤)).Realization) := by
  classical
  have : Finite (FaceLattice P) := hP.finite_faces.to_subtype
  obtain ⟨e⟩ := StringSystem.nonempty_homotopyEquiv_firstCell (S := faceStringSystem hP hf)
    (contractibleSpace_firstCell hP hf) (topCell hn)
  exact ⟨⟨{(minVertex hP hf (topCell hn)).1},
      (isFace_singleton_iff hP).2 (minVertex hP hf (topCell hn)).2⟩,
    ⟨_, (minVertex hP hf (topCell hn)).2, rfl, isMinOn_minVertex hP hf (topCell hn)⟩,
    ⟨(Nerve.orderComplexHomeomorphOfOrderIso
      (properStringOrderIso hP hf hn).symm).toHomotopyEquiv.trans
      (e.trans (Nerve.orderComplexHomeomorphOfOrderIso
        (firstCellOrderIso hP hf hn)).toHomotopyEquiv)⟩⟩

/-- **The theorem of Billera, Kapranov and Sturmfels** (*Cellular strings on polytopes*, 1994): if `P`
is a polytope of dimension `d + 2` and the linear functional `f` is not constant on any edge of `P`,
then the poset of the cellular strings on `P` other than `(P)` is homotopy equivalent to the sphere of
dimension `d`. -/
theorem nonempty_homotopyEquiv_sphere_cellularString {d : ℕ} (hd : affineDim P = d + 2) :
    Nonempty ((orderComplex (ProperCellularString hP hf)).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have hn : P.Nontrivial := by
    by_contra hcon
    rw [not_nontrivial_iff, ← affineDim_eq_zero_iff_subsingleton] at hcon
    omega
  obtain ⟨v, ⟨x, -, hv, -⟩, ⟨e⟩⟩ := nonempty_homotopyEquiv_Ioo_cellularString hP hf hn
  have h1 : faceRank v.1 = 1 := by
    rw [hv, faceRank_of_nonempty (singleton_nonempty x), affineDim_singleton]
  have h2 : faceRank (⊤ : FaceLattice P).1 = d + 3 := by
    change faceRank P = _
    rw [faceRank_of_nonempty hn.nonempty, hd]
  have hlt : v < ⊤ := lt_top_iff_ne_top.2 fun h => by
    rw [h, h2] at h1
    omega
  obtain ⟨e'⟩ := nonempty_homeomorph_sphere_Ioo hP hlt (d := d) (by omega)
  exact ⟨e.trans e'.toHomotopyEquiv⟩

end TopComb.Polytopes
