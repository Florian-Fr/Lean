module

public import TopComb.GraphAsymptotics.NaturalConeSplitting
public import TopComb.GraphAsymptotics.VertexCone

/-!
# The vertex maps of two vertices commute

Let `v` and `w` be vertices with disjoint sets of ends. For a letter module `M` the interchange of
the two letters is an isomorphism `(M(1) ^ K)(1) ^ L ≅ (M(1) ^ L)(1) ^ K`, and it is compatible with
the vertex maps of `v` and of `w`. Therefore the vertex map of `w` commutes with the iterated cones
for vertices with other ends.

## Main definitions

* `TopComb.GraphAsymptotics.vertexIncl v M k i`: the inclusion of the summand `M(c - l)` into
  `(M(1) ^ K)(c)`, for `k ∈ K` and a letter `l` of `c`; `TopComb.GraphAsymptotics.vertexDesc`: the
  morphisms from the direct sum of these summands.
* `TopComb.GraphAsymptotics.vertexSwap`: the interchange of two letters.
* `TopComb.GraphAsymptotics.sourceCommute`, `TopComb.GraphAsymptotics.killCommute`: the source and
  the target of the vertex map of `w` commute with the vertex map of `v`.

## Main results

* `TopComb.GraphAsymptotics.vertexIncl_vertexSwap`: the interchange on a summand.
* `TopComb.GraphAsymptotics.map_vertexMap_killSourceIso`,
  `TopComb.GraphAsymptotics.map_vertexMap_killCommIso`: the isomorphisms are compatible with the
  vertex map of `w`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]
  {c d : LetterContent X I} (v w : ConeDatum X) (M : LetterModule X I F)

/-! ### The summands of the source of the vertex map -/

/-- **The inclusion of a summand** of `(M(1) ^ K)(c)`. -/
def vertexIncl (k : v.index) (i : LetterIndex c) :
    M.obj i.rest ⟶ ((vertexSource v).obj M).obj c :=
  ModuleCat.ofHom ((LinearMap.single F (fun _ : v.index => ShiftModule M c) k).comp
    (shiftIncl M i) : M.obj i.rest →ₗ[F] v.index → ShiftModule M c)

variable {v M}

theorem vertexSource_hom_ext {N : ModuleCat F} {f g : ((vertexSource v).obj M).obj c ⟶ N}
    (h : ∀ k i, vertexIncl v M k i ≫ f = vertexIncl v M k i ≫ g) : f = g :=
  ModuleCat.hom_ext (LinearMap.pi_ext' fun k => DirectSum.linearMap_ext F fun i =>
    congrArg ModuleCat.Hom.hom (h k i))

/-- The morphism from `(M(1) ^ K)(c)` with given values on the summands. -/
def vertexDesc {N : ModuleCat F} (a : ∀ (_ : v.index) (i : LetterIndex c), M.obj i.rest ⟶ N) :
    ((vertexSource v).obj M).obj c ⟶ N :=
  ModuleCat.ofHom (∑ k, (DirectSum.toModule F _ _ fun i => (a k i).hom).comp
    (LinearMap.proj k) : (v.index → ShiftModule M c) →ₗ[F] N)

theorem vertexIncl_vertexDesc {N : ModuleCat F}
    (a : ∀ (_ : v.index) (i : LetterIndex c), M.obj i.rest ⟶ N) (k : v.index)
    (i : LetterIndex c) : vertexIncl v M k i ≫ vertexDesc a = a k i := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (LinearMap.sum_apply _ _ _).trans ((Finset.sum_eq_single k (fun j _ hj => ?_)
    fun h => absurd (Finset.mem_univ k) h).trans ?_)
  · exact (congrArg (DirectSum.toModule F _ _ fun i => (a j i).hom) (Pi.single_eq_of_ne
      (M := fun _ : v.index => ShiftModule M c) hj (shiftIncl M i x))).trans (map_zero _)
  · exact (congrArg (DirectSum.toModule F _ _ fun i => (a k i).hom) (Pi.single_eq_same
      (M := fun _ : v.index => ShiftModule M c) k (shiftIncl M i x))).trans
        (DirectSum.toModule_lof _ _ _)

theorem vertexIncl_map (g : c ⟶ d) (hg : ∀ h ∈ v.ends, g.word h = []) (k : v.index)
    (i : LetterIndex c) : vertexIncl v M k i ≫ ((vertexSource v).obj M).map g =
      M.map (i.pushHom g) ≫ vertexIncl v M k (i.push g) := by
  refine (congrArg (vertexIncl v M k i ≫ ·) (killEnds_obj_map g hg)).trans ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun j => ?_)
  change (letterShift.obj M).map g ((Pi.single k (shiftIncl M i x) :
    v.index → ShiftModule M c) j) = (Pi.single k (shiftIncl M (i.push g) (M.map (i.pushHom g) x)) :
      v.index → ShiftModule M d) j
  by_cases hj : j = k
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact letterShift_obj_map_incl g i x
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    exact map_zero ((letterShift.obj M).map g).hom

theorem vertexSource_map_eq_zero (g : c ⟶ d) (hg : ¬∀ h ∈ v.ends, g.word h = []) :
    ((vertexSource v).obj M).map g = 0 := killEnds_obj_map_eq_zero g hg

theorem vertexIncl_map_app {N : LetterModule X I F} (f : M ⟶ N) (k : v.index)
    (i : LetterIndex c) : vertexIncl v M k i ≫ ((vertexSource v).map f).app c =
      f.app i.rest ≫ vertexIncl v N k i := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun j => ?_)
  change (letterShift.map f).app c ((Pi.single k (shiftIncl M i x) :
    v.index → ShiftModule M c) j) = (Pi.single k (shiftIncl N i (f.app i.rest x)) :
      v.index → ShiftModule N c) j
  by_cases hj : j = k
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact letterShift_map_app_incl f i x
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    exact map_zero ((letterShift.map f).app c).hom

theorem vertexIncl_map_assoc (g : c ⟶ d) (hg : ∀ h ∈ v.ends, g.word h = []) (k : v.index)
    (i : LetterIndex c) {N : ModuleCat F} (f : ((vertexSource v).obj M).obj d ⟶ N) :
    vertexIncl v M k i ≫ ((vertexSource v).obj M).map g ≫ f =
      M.map (i.pushHom g) ≫ vertexIncl v M k (i.push g) ≫ f := by
  rw [← Category.assoc, vertexIncl_map g hg, Category.assoc]

theorem vertexIncl_map_app_assoc {N : LetterModule X I F} (f : M ⟶ N) (k : v.index)
    (i : LetterIndex c) {N' : ModuleCat F} (f' : ((vertexSource v).obj N).obj c ⟶ N') :
    vertexIncl v M k i ≫ ((vertexSource v).map f).app c ≫ f' =
      f.app i.rest ≫ vertexIncl v N k i ≫ f' := by
  rw [← Category.assoc, vertexIncl_map_app, Category.assoc]

/-- The vertex map on a summand. -/
theorem vertexIncl_vertexMap (k : v.index) (i : LetterIndex c) :
    vertexIncl v M k i ≫ ((vertexMap v).app M).app c =
      M.map (i.hom (v.pos k)) - M.map (i.hom (v.neg k)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (LinearMap.congr_fun (vertexMap_app_app v M c) _).trans ?_
  refine (vertexLinear_apply v M c (Pi.single k (shiftIncl M i x))).trans
    ((Finset.sum_eq_single k (fun j _ hj => ?_)
    fun h => absurd (Finset.mem_univ k) h).trans ?_)
  · rw [Pi.single_eq_of_ne hj, map_zero, map_zero, sub_zero]
  · rw [Pi.single_eq_same, actionMap_incl, actionMap_incl]
    rfl

/-- Two morphisms with the same words lead to the same summands. -/
theorem map_vertexIncl_congr {i j : LetterIndex d} (f : c ⟶ i.rest) (g : c ⟶ j.rest)
    (hl : i.letter = j.letter) (hw : f.word = g.word) (k : v.index) :
    M.map f ≫ vertexIncl v M k i = M.map g ≫ vertexIncl v M k j :=
  ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (Pi.single k) (shiftIncl_map_eq M f g hl hw x))

variable {w}

/-- Two morphisms with the same words lead to the same summands, for two letters. -/
theorem map_vertexIncl_vertexIncl_congr {i j : LetterIndex d} {i' : LetterIndex i.rest}
    {j' : LetterIndex j.rest} (f : c ⟶ i'.rest) (g : c ⟶ j'.rest) (hl : i.letter = j.letter)
    (hl' : i'.letter = j'.letter) (hw : f.word = g.word) (k : v.index) (k' : w.index) :
    M.map f ≫ vertexIncl w M k' i' ≫ vertexIncl v ((vertexSource w).obj M) k i =
      M.map g ≫ vertexIncl w M k' j' ≫ vertexIncl v ((vertexSource w).obj M) k j := by
  obtain ⟨l, ⟨s⟩, hi⟩ := i
  obtain ⟨m, ⟨t⟩, hj⟩ := j
  obtain ⟨l', i', hi'⟩ := i'
  obtain ⟨m', j', hj'⟩ := j'
  obtain rfl : l = m := hl
  obtain rfl : l' = m' := hl'
  obtain rfl : i' = j' := LetterContent.ext (f.sum_word.symm.trans (hw ▸ g.sum_word))
  obtain rfl : f = g := LetterHom.ext hw
  obtain rfl : l' ::ₘ i'.content = s := hi'
  obtain rfl : l' ::ₘ i'.content = t := hj'
  rfl

theorem vertexSource_vertexSource_hom_ext {N : ModuleCat F}
    {f g : ((vertexSource v).obj ((vertexSource w).obj M)).obj c ⟶ N}
    (h : ∀ k i k' j, vertexIncl w M k' j ≫ vertexIncl v ((vertexSource w).obj M) k i ≫ f =
      vertexIncl w M k' j ≫ vertexIncl v ((vertexSource w).obj M) k i ≫ g) : f = g :=
  vertexSource_hom_ext fun k i => vertexSource_hom_ext fun k' j => h k i k' j

/-! ### The interchange of two letters -/

/-- The first letter after the interchange. -/
abbrev outerLetter (i : LetterIndex c) (j : LetterIndex i.rest) : LetterIndex c :=
  ⟨j.letter, ⟨i.letter ::ₘ j.rest.content⟩, by
    rw [Multiset.cons_swap, j.cons_eq, i.cons_eq]⟩

/-- The second letter after the interchange. -/
abbrev innerLetter (i : LetterIndex c) (j : LetterIndex i.rest) :
    LetterIndex (outerLetter i j).rest := ⟨i.letter, j.rest, rfl⟩

variable (v w M)

/-- **The interchange of two letters** for one content. -/
def vertexSwapApp (c : LetterContent X I) : ((vertexSource v).obj ((vertexSource w).obj M)).obj c ⟶
    ((vertexSource w).obj ((vertexSource v).obj M)).obj c :=
  vertexDesc fun k i => vertexDesc fun k' j =>
    vertexIncl v M k (innerLetter i j) ≫
      vertexIncl w ((vertexSource v).obj M) k' (outerLetter i j)

variable {v w M}

/-- **The interchange of two letters on a summand.** -/
theorem vertexIncl_vertexSwapApp (k : v.index) (i : LetterIndex c) (k' : w.index)
    (j : LetterIndex i.rest) : vertexIncl w M k' j ≫
      vertexIncl v ((vertexSource w).obj M) k i ≫ vertexSwapApp v w M c =
        vertexIncl v M k (innerLetter i j) ≫
          vertexIncl w ((vertexSource v).obj M) k' (outerLetter i j) := by
  rw [vertexSwapApp, vertexIncl_vertexDesc]
  exact vertexIncl_vertexDesc _ _ _

theorem vertexIncl_vertexSwapApp_assoc (k : v.index) (i : LetterIndex c) (k' : w.index)
    (j : LetterIndex i.rest) {N : ModuleCat F}
    (f : ((vertexSource w).obj ((vertexSource v).obj M)).obj c ⟶ N) : vertexIncl w M k' j ≫
      vertexIncl v ((vertexSource w).obj M) k i ≫ vertexSwapApp v w M c ≫ f =
        vertexIncl v M k (innerLetter i j) ≫
          vertexIncl w ((vertexSource v).obj M) k' (outerLetter i j) ≫ f := by
  have h := congrArg (· ≫ f) (vertexIncl_vertexSwapApp (M := M) k i k' j)
  simpa only [Category.assoc] using h

theorem vertexSwapApp_comp (c : LetterContent X I) :
    vertexSwapApp v w M c ≫ vertexSwapApp w v M c = 𝟙 _ :=
  vertexSource_vertexSource_hom_ext fun k i k' j => by
    rw [vertexIncl_vertexSwapApp_assoc, vertexIncl_vertexSwapApp, Category.comp_id]
    have h := map_vertexIncl_vertexIncl_congr (M := M) (v := v) (w := w)
      (i := outerLetter (outerLetter i j) (innerLetter i j)) (j := i)
      (i' := innerLetter (outerLetter i j) (innerLetter i j)) (j' := j)
      (𝟙 j.rest) (𝟙 j.rest) rfl rfl rfl k k'
    rwa [M.map_id, Category.id_comp, Category.id_comp] at h

theorem vertexSwapApp_naturality (g : c ⟶ d) :
    ((vertexSource v).obj ((vertexSource w).obj M)).map g ≫ vertexSwapApp v w M d =
      vertexSwapApp v w M c ≫ ((vertexSource w).obj ((vertexSource v).obj M)).map g := by
  refine vertexSource_vertexSource_hom_ext fun k i k' j => ?_
  rw [vertexIncl_vertexSwapApp_assoc]
  by_cases h1 : ∀ h ∈ v.ends, g.word h = [] <;> by_cases h2 : ∀ h ∈ w.ends, g.word h = []
  · rw [vertexIncl_map_assoc g h1, vertexIncl_map g h2]
    refine (vertexIncl_map_assoc (M := M) (i.pushHom g) h2 k' j _).trans ?_
    refine Eq.trans ?_ (vertexIncl_map_assoc (M := M) ((outerLetter i j).pushHom g) h1 k
      (innerLetter i j) _).symm
    refine (congrArg (M.map (j.pushHom (i.pushHom g)) ≫ ·)
      (vertexIncl_vertexSwapApp (M := M) k (i.push g) k' (j.push (i.pushHom g)))).trans ?_
    exact map_vertexIncl_vertexIncl_congr (M := M) (v := w) (w := v)
      (i' := innerLetter (i.push g) (j.push (i.pushHom g)))
      (j' := (innerLetter i j).push ((outerLetter i j).pushHom g)) _ _ rfl rfl rfl k' k
  · rw [vertexIncl_map_assoc g h1, vertexSource_map_eq_zero g h2, comp_zero, comp_zero]
    exact (congrArg (vertexIncl w M k' j ≫ ·) ((congrArg (· ≫ _)
      (vertexSource_map_eq_zero (M := M) (i.pushHom g) h2)).trans zero_comp)).trans comp_zero
  · rw [vertexIncl_map g h2, vertexSource_map_eq_zero g h1, zero_comp, comp_zero, comp_zero]
    exact ((congrArg (vertexIncl v M k (innerLetter i j) ≫ ·) ((congrArg (· ≫ _)
      (vertexSource_map_eq_zero (M := M) ((outerLetter i j).pushHom g) h1)).trans
        zero_comp)).trans comp_zero).symm
  · rw [vertexSource_map_eq_zero g h1, vertexSource_map_eq_zero g h2, zero_comp, comp_zero,
      comp_zero, comp_zero]
    exact comp_zero.symm

variable (v w)

/-- **The interchange of two letters**: `(M(1) ^ L)(1) ^ K ≅ (M(1) ^ K)(1) ^ L`. -/
def vertexSwap : vertexSource w ⋙ vertexSource v (I := I) (F := F) ≅
    vertexSource v ⋙ vertexSource w :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun c =>
    ⟨vertexSwapApp v w M c, vertexSwapApp w v M c, vertexSwapApp_comp c, vertexSwapApp_comp c⟩)
      vertexSwapApp_naturality) fun {M N} f => by
    ext c : 2
    refine vertexSource_vertexSource_hom_ext fun k i k' j => ?_
    change _ ≫ _ ≫ ((vertexSource v).map ((vertexSource w).map f)).app c ≫ vertexSwapApp v w N c =
      _ ≫ _ ≫ vertexSwapApp v w M c ≫ ((vertexSource w).map ((vertexSource v).map f)).app c
    rw [vertexIncl_map_app_assoc, vertexIncl_map_app_assoc, vertexIncl_vertexSwapApp,
      vertexIncl_vertexSwapApp_assoc, vertexIncl_map_app, vertexIncl_map_app_assoc]

/-! ### The vertex maps commute -/

variable {v w} {S : Set X}

theorem letterIndex_hom_word_eq_nil (h : Disjoint v.ends S) {y : X} (hy : y ∈ v.ends)
    (i : LetterIndex c) : ∀ z ∈ S, (i.hom y).word z = [] := fun z hz => by
  rw [LetterIndex.hom_word, ite_eq_right]
  rintro rfl
  exact Set.disjoint_left.1 h hy hz

/-- The vertex map does not change if letters at other ends are killed. -/
theorem vertexMap_killEnds_app (h : Disjoint v.ends S) (M : LetterModule X I F)
    (c : LetterContent X I) : ((vertexMap v).app ((killEnds S).obj M)).app c =
      ((vertexMap v).app M).app c :=
  vertexSource_hom_ext (M := (killEnds S).obj M) fun k i => by
    rw [vertexIncl_vertexMap, killEnds_obj_map _ (letterIndex_hom_word_eq_nil h (v.pos_mem k) i),
      killEnds_obj_map _ (letterIndex_hom_word_eq_nil h (v.neg_mem k) i)]
    exact (vertexIncl_vertexMap (M := M) k i).symm

/-- The vertex map of `v` on a summand of `(M(1) ^ L)(1) ^ K`. -/
theorem vertexIncl_vertexIncl_vertexMap (h : Disjoint v.ends w.ends) (k : v.index)
    (i : LetterIndex c) (k' : w.index) (j : LetterIndex i.rest) :
    vertexIncl w M k' j ≫ vertexIncl v ((vertexSource w).obj M) k i ≫
      ((vertexMap v).app ((vertexSource w).obj M)).app c =
    (M.map ((innerLetter i j).hom (v.pos k)) - M.map ((innerLetter i j).hom (v.neg k))) ≫
      vertexIncl w M k' (outerLetter i j) := by
  refine (congrArg (vertexIncl w M k' j ≫ ·)
    (vertexIncl_vertexMap (M := (vertexSource w).obj M) k i)).trans ?_
  refine (Preadditive.comp_sub _ _ _).trans
    (Eq.trans ?_ (Preadditive.sub_comp _ _ _).symm)
  refine congrArg₂ (· - ·) ?_ ?_
  · exact (vertexIncl_map _ (letterIndex_hom_word_eq_nil h (v.pos_mem k) i) k' j).trans
      (map_vertexIncl_congr (i := j.push (i.hom (v.pos k))) (j := outerLetter i j)
        (j.pushHom (i.hom (v.pos k))) ((innerLetter i j).hom (v.pos k)) rfl rfl k')
  · exact (vertexIncl_map _ (letterIndex_hom_word_eq_nil h (v.neg_mem k) i) k' j).trans
      (map_vertexIncl_congr (i := j.push (i.hom (v.neg k))) (j := outerLetter i j)
        (j.pushHom (i.hom (v.neg k))) ((innerLetter i j).hom (v.neg k)) rfl rfl k')

/-- The interchange of two letters is compatible with the vertex map of `v`. -/
theorem vertexSwapApp_vertexMap (h : Disjoint v.ends w.ends) : vertexSwapApp v w M c ≫
    ((vertexSource w).map ((vertexMap v).app M)).app c =
      ((vertexMap v).app ((vertexSource w).obj M)).app c := by
  refine vertexSource_vertexSource_hom_ext fun k i k' j => ?_
  refine (vertexIncl_vertexSwapApp_assoc (M := M) k i k' j _).trans
    (Eq.trans ?_ (vertexIncl_vertexIncl_vertexMap h k i k' j).symm)
  refine (congrArg (vertexIncl v M k (innerLetter i j) ≫ ·)
    (vertexIncl_map_app ((vertexMap v).app M) k' (outerLetter i j))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (vertexIncl_vertexMap (M := M) k (innerLetter i j)))

theorem vertexSource_killEnds_map (g : c ⟶ d) : ((vertexSource v).obj ((killEnds S).obj M)).map g =
    ((killEnds S).obj ((vertexSource v).obj M)).map g := by
  have h3 := killEnds_obj_map (S := S) (M := (vertexSource v).obj M) g
  have h4 := killEnds_obj_map_eq_zero (S := S) (M := (vertexSource v).obj M) g
  by_cases h1 : ∀ h ∈ v.ends, g.word h = []
  · refine vertexSource_hom_ext (M := (killEnds S).obj M) fun k i => ?_
    refine (vertexIncl_map (M := (killEnds S).obj M) g h1 k i).trans ?_
    by_cases h2 : ∀ h ∈ S, g.word h = []
    · refine Eq.trans ?_ (congrArg (vertexIncl v M k i ≫ ·) (h3 h2)).symm
      exact (congrArg (· ≫ _) (killEnds_obj_map (i.pushHom g) h2)).trans
        (vertexIncl_map (M := M) g h1 k i).symm
    · refine Eq.trans ?_ (congrArg (vertexIncl v M k i ≫ ·) (h4 h2)).symm
      exact (congrArg (· ≫ _) (killEnds_obj_map_eq_zero (i.pushHom g) h2)).trans
        (zero_comp.trans comp_zero.symm)
  · refine (vertexSource_map_eq_zero (M := (killEnds S).obj M) g h1).trans ?_
    by_cases h2 : ∀ h ∈ S, g.word h = []
    · exact ((h3 h2).trans (vertexSource_map_eq_zero (M := M) g h1)).symm
    · exact (h4 h2).symm

variable (v S)

/-- The source of the vertex map commutes with the killing of letters. -/
def killSourceIso : killEnds S ⋙ vertexSource v (I := I) (F := F) ≅ vertexSource v ⋙ killEnds S :=
  NatIso.ofComponents (fun M => NatIso.ofComponents
    (fun c => Iso.refl (((vertexSource v).obj M).obj c)) fun g =>
      (Category.comp_id (((vertexSource v).obj ((killEnds S).obj M)).map g)).trans
        ((vertexSource_killEnds_map (v := v) (S := S) (M := M) g).trans
          (Category.id_comp (((killEnds S).obj ((vertexSource v).obj M)).map g)).symm)) fun f => by
    ext c : 2
    exact (Category.comp_id (((vertexSource v).map f).app c)).trans
      (Category.id_comp (((vertexSource v).map f).app c)).symm

/-- The killing of letters at two sets of ends commutes. -/
def killCommIso (S S' : Set X) :
    killEnds S ⋙ killEnds S' (I := I) (F := F) ≅ killEnds S' ⋙ killEnds S :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun c => Iso.refl _) fun {c d} g => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (if ∀ x ∈ S', g.word x = [] then if ∀ x ∈ S, g.word x = [] then M.map g else 0
      else 0) = if ∀ x ∈ S, g.word x = [] then if ∀ x ∈ S', g.word x = [] then M.map g else 0
      else 0
    split_ifs <;> rfl) fun f => by
    ext c : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {v S}

/-- **The vertex map of `v` commutes with the killing of letters** at other ends. -/
def killCommute (h : Disjoint v.ends S) :
    NatCommute (vertexMap (I := I) (F := F) v) (killEnds S) where
  source := killSourceIso v S
  target := killCommIso S v.ends
  comm := by
    ext M c : 4
    exact (Category.comp_id _).trans ((vertexMap_killEnds_app h M c).trans
      (Category.id_comp (((vertexMap v).app M).app c)).symm)

/-- **The vertex map of `v` commutes with the source of the vertex map of `w`** if the sets of ends
are disjoint. -/
def sourceCommute (h : Disjoint v.ends w.ends) :
    NatCommute (vertexMap (I := I) (F := F) v) (vertexSource w) where
  source := vertexSwap v w
  target := (killSourceIso w v.ends).symm
  comm := by
    ext M c : 4
    exact (Category.comp_id _).trans (vertexSwapApp_vertexMap (M := M) (c := c) h).symm

/-- The interchange of two letters is compatible with the vertex map of `w`. -/
theorem map_vertexMap_killSourceIso (h : Disjoint v.ends w.ends) (M : LetterModule X I F) :
    (vertexSource v).map ((vertexMap w).app M) ≫ (killCommute h).source.hom.app M =
      (sourceCommute h).source.hom.app M ≫ (vertexMap w).app ((vertexSource v).obj M) := by
  ext c : 2
  refine (Category.comp_id _).trans (Eq.trans ?_ (congrArg (vertexSwapApp v w M c ≫ ·)
    (vertexSwapApp_vertexMap (M := M) (c := c) h.symm)))
  exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (vertexSwapApp_comp c).symm)).trans
    (Category.assoc _ _ _)

/-- The interchange of the killing of letters is compatible with the vertex map of `w`. -/
theorem map_vertexMap_killCommIso (h : Disjoint v.ends w.ends) (M : LetterModule X I F) :
    (killEnds v.ends).map ((vertexMap w).app M) ≫ (killCommute h).target.hom.app M =
      (sourceCommute h).target.hom.app M ≫ (vertexMap w).app ((killEnds v.ends).obj M) := by
  ext c : 2
  exact (Category.comp_id _).trans ((vertexMap_killEnds_app h.symm M c).symm.trans
    (Category.id_comp (((vertexMap w).app ((killEnds v.ends).obj M)).app c)).symm)

end TopComb.GraphAsymptotics
