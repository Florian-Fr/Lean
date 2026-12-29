module

public import TopComb.GraphAsymptotics.ContentTensor
public import TopComb.GraphAsymptotics.NaturalConeSplitting
public import TopComb.GraphAsymptotics.VertexCone

/-!
# Tensor products and cones at vertices

Let `v` be a vertex, and let `Q` be a letter set (`TopComb.GraphAsymptotics.LetterSet`) whose ends
are not ends at `v`. The vertex map `D(1) ^ K → D` commutes with the tensor product with `F[Q]`, and
therefore the cone at `v` of `D ⊗ F[Q]` is the tensor product of the cone of `D` with `F[Q]`. The
same holds for the functor that lets the letters at some ends act as zero, if these are not ends at
`v`.

## Main definitions

* `TopComb.GraphAsymptotics.letterFamily K`: the letter set of the pairs of an element of `K` and a
  letter, where all letters act on the other factor of a tensor product;
  `TopComb.GraphAsymptotics.letterFamilyIso`: `D ⊗ F[letterFamily K] ≅ D(1) ^ K`.
* `TopComb.GraphAsymptotics.vertexCommuteTensor`, `TopComb.GraphAsymptotics.vertexCommuteKill`: the
  vertex map commutes with tensor products and with `TopComb.GraphAsymptotics.killEnds`.
* `TopComb.GraphAsymptotics.iteratedConeIso`: a functor that commutes with the vertex maps of a list
  of vertices commutes with the iterated cone.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Sections 2 and 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Classical DirectSum

universe u

namespace TopComb.GraphAsymptotics

open LetterSet

variable {X : Type u} {I : Type} [Fintype X] {F : Type u} [Field F] {Q : LetterSet X I}
  {c d : LetterContent X I} {D : LetterModule X I F}

/-! ### Tensor products and the killing of ends -/

namespace LetterSet

/-- **The tensor product commutes with `killEnds S`** if `S` does not meet the set of ends of `Q`.
-/
def killTensorIso {S : Set X} (h : Disjoint S Q.ends) :
    killEnds S ⋙ Q.tensor (F := F) ≅ Q.tensor ⋙ killEnds S :=
  NatIso.ofComponents (fun D => NatIso.ofComponents (fun c => Iso.refl _) fun {c d} w =>
    tensor_hom_ext fun i x => by
      have h1 : (Q.tensor.obj ((killEnds S).obj D)).map w (Q.incl ((killEnds S).obj D) i x) =
          ((killEnds S).obj (Q.tensor.obj D)).map w (Q.incl D i x) := by
        refine (tensor_obj_map_incl w i x).trans ?_
        have hS (y) (hy : y ∈ S) : (i.pushHom w).word y = w.word y :=
          offWord_of_notMem (Set.disjoint_left.1 h hy)
        by_cases hw : ∀ y ∈ S, w.word y = []
        · rw [killEnds_obj_map w hw, killEnds_obj_map (i.pushHom w) fun y hy =>
            (hS y hy).trans (hw y hy)]
          exact (tensor_obj_map_incl (D := D) w i x).symm
        · rw [killEnds_obj_map_eq_zero w hw, killEnds_obj_map_eq_zero (i.pushHom w) fun h2 =>
            hw fun y hy => (hS y hy).symm.trans (h2 y hy)]
          exact map_zero _
      exact h1) fun f => by
    ext c : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end LetterSet

/-- The functors `killEnds S` and `killEnds S'` commute. -/
def killKillIso (S S' : Set X) :
    killEnds S ⋙ killEnds S' (I := I) (F := F) ≅ killEnds S' ⋙ killEnds S :=
  NatIso.ofComponents (fun D => NatIso.ofComponents (fun c => Iso.refl _) fun {c d} w => by
    have h1 : ((killEnds S').obj ((killEnds S).obj D)).map w =
        ((killEnds S).obj ((killEnds S').obj D)).map w := by
      change (if ∀ x ∈ S', w.word x = [] then if ∀ x ∈ S, w.word x = [] then D.map w else 0
        else 0) = if ∀ x ∈ S, w.word x = [] then if ∀ x ∈ S', w.word x = [] then D.map w else 0
        else 0
      split_ifs <;> rfl
    exact (Category.comp_id _).trans (h1.trans (Category.id_comp _).symm)) fun f => by
    ext c : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-! ### Letters as a letter set -/

/-- The pairs of an element of `K` and a letter. No letter acts on these pairs. -/
def letterFamily (X : Type u) [Fintype X] (I : Type) (K : Type u) : LetterSet X I where
  carrier := K × I
  ends := ∅
  content q := {q.2}
  act _ q := q
  content_act w q := by simp [offWord]
  act_congr _ _ := rfl
  act_nil _ := rfl
  act_append _ _ _ := rfl

namespace LetterSet

variable {K : Type u}

/-- The letter that is split off. -/
def Index.toLetter (i : (letterFamily X I K).Index c) : LetterIndex c :=
  ⟨i.elt.2, i.rest, (Multiset.singleton_add _ _).symm.trans i.add_eq⟩

/-- The summand for a letter and an element of `K`. -/
def Index.ofLetter (k : K) (i : LetterIndex c) : (letterFamily X I K).Index c :=
  ⟨(k, i.letter), i.rest, (Multiset.singleton_add _ _).trans i.cons_eq⟩

end LetterSet

variable (D) (K : Type u)

/-- The map `D ⊗ F[letterFamily K] ⟶ D(1) ^ K`. -/
def letterFamilyHom :
    (letterFamily X I K).tensor.obj D ⟶ (letterShift ⋙ letterPow K).obj D :=
  descTensor (fun c i => ModuleCat.ofHom
    ((LinearMap.single F (fun _ : K => ShiftModule D c) i.elt.1).comp
      (shiftIncl D i.toLetter))) fun {c d} w i x => by
    refine funext fun k => ?_
    change (Pi.single i.elt.1 (shiftIncl D (i.push w).toLetter (D.map (i.pushHom w) x)) :
      K → ShiftModule D d) k = (letterShift.obj D).map w ((Pi.single i.elt.1
        (shiftIncl D i.toLetter x) : K → ShiftModule D c) k)
    by_cases hk : k = i.elt.1
    · subst hk
      rw [Pi.single_eq_same, Pi.single_eq_same]
      refine Eq.trans ?_ (letterShift_obj_map_incl w i.toLetter x).symm
      exact shiftIncl_map_eq D (i := (i.push w).toLetter) (j := i.toLetter.push w) _ _ rfl
        (funext fun x => offWord_of_notMem (Set.notMem_empty x)) x
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
      exact (map_zero ((letterShift.obj D).map w).hom).symm

theorem letterFamilyHom_app_incl (i : (letterFamily X I K).Index c) (x : D.obj i.rest) :
    (letterFamilyHom D K).app c (incl _ D i x) =
      (Pi.single i.elt.1 (shiftIncl D i.toLetter x) : K → ShiftModule D c) :=
  descTensor_app_incl _ _ i x

instance isIso_letterFamilyHom_app [Fintype K] (c : LetterContent X I) :
    IsIso ((letterFamilyHom D K).app c) := by
  let a (k : K) : ShiftModule D c →ₗ[F] (letterFamily X I K).TensorModule D c :=
    DirectSum.toModule F _ _ fun i => incl _ D (Index.ofLetter k i)
  let g : (K → ShiftModule D c) →ₗ[F] (letterFamily X I K).TensorModule D c :=
    ∑ k, (a k).comp (LinearMap.proj k)
  have hg (k : K) (i : LetterIndex c) (x : D.obj i.rest) :
      g (Pi.single k (shiftIncl D i x)) = incl _ D (Index.ofLetter k i) x := by
    have h1 (k' : K) (hk : k' ≠ k) :
        a k' ((Pi.single k (shiftIncl D i x) : K → ShiftModule D c) k') = 0 := by
      rw [Pi.single_eq_of_ne hk, map_zero]
    have h2 : a k ((Pi.single k (shiftIncl D i x) : K → ShiftModule D c) k) =
        incl _ D (Index.ofLetter k i) x := by
      rw [Pi.single_eq_same]
      exact DirectSum.toModule_lof _ _ _
    exact (LinearMap.sum_apply _ _ _).trans ((Finset.sum_eq_single k (fun k' _ hk => h1 k' hk)
      (fun h => (h (Finset.mem_univ k)).elim)).trans h2)
  refine ⟨ModuleCat.ofHom g, tensor_hom_ext fun i x => ?_, ModuleCat.hom_ext ?_⟩
  · exact (congrArg g (letterFamilyHom_app_incl D K i x)).trans (hg _ _ _)
  · refine LinearMap.pi_ext' fun k => DirectSum.linearMap_ext F fun i => LinearMap.ext fun x => ?_
    exact (congrArg ((letterFamilyHom D K).app c) (hg k i x)).trans
      (letterFamilyHom_app_incl D K (Index.ofLetter k i) x)

/-- **Letters as a letter set**: `D ⊗ F[letterFamily K] ≅ D(1) ^ K`. -/
def letterFamilyIso [Fintype K] :
    (letterFamily X I K).tensor (F := F) ≅ letterShift ⋙ letterPow K :=
  have (D : LetterModule X I F) : IsIso (letterFamilyHom D K) := NatIso.isIso_of_isIso_app _
  NatIso.ofComponents (fun D => asIso (letterFamilyHom D K)) fun {D D'} f =>
    tensor_obj_hom_ext fun c i x => by
      have h1 : (letterFamilyHom D' K).app c
          (((letterFamily X I K).tensor.map f).app c (incl _ D i x)) =
          ((letterShift ⋙ letterPow K).map f).app c
            ((letterFamilyHom D K).app c (incl _ D i x)) := by
        rw [tensor_map_app_incl, letterFamilyHom_app_incl, letterFamilyHom_app_incl]
        refine funext fun k => ?_
        change _ = (letterShift.map f).app c ((Pi.single i.elt.1
          (shiftIncl D i.toLetter x) : K → ShiftModule D c) k)
        by_cases hk : k = i.elt.1
        · subst hk
          rw [Pi.single_eq_same, Pi.single_eq_same]
          exact (letterShift_map_app_incl f i.toLetter x).symm
        · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
          exact (map_zero ((letterShift.map f).app c).hom).symm
      exact h1

/-! ### The vertex map commutes with tensor products -/

section VertexMap

variable (v : ConeDatum X)

/-- The source of the vertex map as a tensor product. -/
def vertexSourceIso :
    (letterFamily X I v.index).tensor (F := F) ⋙ killEnds v.ends ≅ vertexSource v :=
  Functor.isoWhiskerRight (letterFamilyIso v.index) (killEnds v.ends)

/-- The vertex map, with the letters as a letter set. -/
def vertexMapTensor :
    (letterFamily X I v.index).tensor ⋙ killEnds v.ends ⟶ killEnds (F := F) v.ends :=
  (vertexSourceIso v).hom ≫ vertexMap v

theorem vertexSourceIso_comp : (vertexSourceIso (I := I) (F := F) v).hom ≫ vertexMap v =
    vertexMapTensor v ≫ (Iso.refl _).hom := (Category.comp_id _).symm

variable {D v}

theorem vertexMapTensor_app_incl (i : (letterFamily X I v.index).Index c) (x : D.obj i.rest) :
    ((vertexMapTensor v).app D).app c (incl _ D i x) =
      D.map (i.toLetter.hom (v.pos i.elt.1)) x - D.map (i.toLetter.hom (v.neg i.elt.1)) x := by
  have h1 : ((vertexMapTensor v).app D).app c (incl _ D i x) =
      vertexLinear v D c (Pi.single i.elt.1 (shiftIncl D i.toLetter x)) :=
    (congrArg (((vertexMap v).app D).app c) (letterFamilyHom_app_incl D v.index i x)).trans
      (LinearMap.congr_fun (vertexMap_app_app v D c) _)
  rw [h1, vertexLinear_apply, Finset.sum_eq_single i.elt.1, Pi.single_eq_same]
  · exact congrArg₂ (· - ·) (actionMap_incl _ _ _) (actionMap_incl _ _ _)
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, map_zero, map_zero, sub_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The action of a letter at an end outside `Q` on a summand of `D ⊗ F[Q]`. -/
theorem tensor_map_hom_incl {h : X} (hh : h ∉ Q.ends) (i : LetterIndex c)
    (j : Q.Index i.rest) (x : D.obj j.rest) (hc : Q.content j.elt + (i.letter ::ₘ j.rest.content) =
      c.content) : (Q.tensor.obj D).map (i.hom h) (incl Q D j x) =
      incl Q D ⟨j.elt, ⟨i.letter ::ₘ j.rest.content⟩, hc⟩
        (D.map (LetterIndex.hom (c := ⟨i.letter ::ₘ j.rest.content⟩) h ⟨i.letter, j.rest, rfl⟩)
          x) := by
  refine (tensor_obj_map_incl (i.hom h) j x).trans ?_
  refine incl_map_eq (i := j.push (i.hom h)) (j := ⟨j.elt, ⟨i.letter ::ₘ j.rest.content⟩, hc⟩)
    (j.pushHom (i.hom h)) _ (act_of_forall (fun y hy => ?_) _) (funext fun y => ?_) x
  · exact ite_eq_right fun h' : y = h => hh (h' ▸ hy)
  · by_cases hy : y ∈ Q.ends
    · exact (offWord_of_mem hy).trans (ite_eq_right fun h' : y = h => hh (h' ▸ hy)).symm
    · exact offWord_of_notMem hy

/-- The index of the outer summand after the interchange of the two tensor products. -/
def outerIndex (i : (letterFamily X I v.index).Index c) (j : Q.Index i.rest) : Q.Index c :=
  ⟨j.elt, ⟨i.elt.2 ::ₘ j.rest.content⟩, by
    rw [Multiset.add_cons, j.add_eq]
    exact i.toLetter.cons_eq⟩

/-- The index of the inner summand after the interchange of the two tensor products. -/
def innerIndex (i : (letterFamily X I v.index).Index c) (j : Q.Index i.rest) :
    (letterFamily X I v.index).Index (outerIndex i j).rest :=
  ⟨i.elt, j.rest, Multiset.singleton_add _ _⟩

theorem vertexMapTensor_tensor_incl (h : Disjoint v.ends Q.ends)
    (i : (letterFamily X I v.index).Index c) (j : Q.Index i.rest) (x : D.obj j.rest) :
    ((vertexMapTensor v).app (Q.tensor.obj D)).app c (incl _ (Q.tensor.obj D) i (incl Q D j x)) =
      incl Q D (outerIndex i j)
        (((vertexMapTensor v).app D).app _ (incl _ D (innerIndex i j) x)) := by
  rw [vertexMapTensor_app_incl (D := D) (innerIndex i j) x, map_sub]
  refine (vertexMapTensor_app_incl (D := Q.tensor.obj D) i (incl Q D j x)).trans ?_
  exact congrArg₂ (· - ·)
    (tensor_map_hom_incl (Set.disjoint_left.1 h (v.pos_mem _)) i.toLetter j x _)
    (tensor_map_hom_incl (Set.disjoint_left.1 h (v.neg_mem _)) i.toLetter j x _)

theorem tensorSwap_letterFamily_incl (i : (letterFamily X I v.index).Index c)
    (j : Q.Index i.rest) (x : D.obj j.rest) :
    ((tensorSwap (F := F) (Q := letterFamily X I v.index) (Q' := Q)
      (Set.empty_disjoint _)).hom.app D).app c (incl _ (Q.tensor.obj D) i (incl Q D j x)) =
      incl Q _ (outerIndex i j) (incl _ D (innerIndex i j) x) := by
  have h3 : D.map (𝟙 j.rest) x = x := by
    rw [D.map_id]
    rfl
  exact (tensorSwap_hom_app_app_incl (Set.empty_disjoint _) i j x (outerIndex i j) (innerIndex i j)
    (𝟙 _) (fun _ => rfl) rfl rfl).trans
      (congrArg (fun y : D.obj (innerIndex i j).rest =>
        incl Q ((letterFamily X I v.index).tensor.obj D) (outerIndex i j)
          (incl _ D (innerIndex i j) y)) h3)

/-- The interchange of the tensor product with `F[Q]` and the letters. -/
abbrev swapLetters (v : ConeDatum X) (Q : LetterSet X I) :
    Q.tensor ⋙ (letterFamily X I v.index).tensor (F := F) ≅
      (letterFamily X I v.index).tensor ⋙ Q.tensor :=
  tensorSwap (Q := letterFamily X I v.index) (Q' := Q) (Set.empty_disjoint _)

theorem vertexMapTensor_tensor_app (h : Disjoint v.ends Q.ends) (D : LetterModule X I F)
    (c : LetterContent X I) : ((vertexMapTensor v).app (Q.tensor.obj D)).app c =
      ((swapLetters v Q).hom.app D).app c ≫ (Q.tensor.map ((vertexMapTensor v).app D)).app c := by
  refine tensor_tensor_hom_ext D fun i j x => ?_
  refine (vertexMapTensor_tensor_incl h i j x).trans ?_
  refine Eq.trans ?_ (congrArg ((Q.tensor.map ((vertexMapTensor v).app D)).app c)
    (tensorSwap_letterFamily_incl i j x)).symm
  exact (tensor_map_app_incl ((vertexMapTensor v).app D) (outerIndex i j) _).symm

/-- The vertex map commutes with the tensor product with `F[Q]`. -/
def vertexCommuteTensorAux (h : Disjoint v.ends Q.ends) :
    NatCommute (vertexMapTensor (F := F) v) Q.tensor :=
  .ofComp (swapLetters v Q) (killTensorIso h).symm fun D => NatTrans.ext (funext fun c =>
    (Category.comp_id _).trans ((vertexMapTensor_tensor_app h D c).trans
      (congrArg (· ≫ (Q.tensor.map ((vertexMapTensor v).app D)).app c)
        (Category.comp_id (((swapLetters v Q).hom.app D).app c)).symm)))

/-- **The vertex map commutes with the tensor product** with `F[Q]` if the ends of `Q` are not ends
at `v`. -/
def vertexCommuteTensor (h : Disjoint v.ends Q.ends) :
    NatCommute (vertexMap (F := F) v) Q.tensor :=
  (vertexCommuteTensorAux h).ofIsoNat
    (vertexSourceIso v) (Iso.refl _) (vertexSourceIso_comp v)

theorem vertexMapTensor_app_app (v : ConeDatum X) (D : LetterModule X I F)
    (c : LetterContent X I) : ((vertexMapTensor v).app D).app c =
      descLinear _ D fun i => D.map (i.toLetter.hom (v.pos i.elt.1)) -
        D.map (i.toLetter.hom (v.neg i.elt.1)) :=
  tensor_hom_ext fun i x => (vertexMapTensor_app_incl i x).trans
    (descLinear_incl (fun i : (letterFamily X I v.index).Index c =>
      D.map (i.toLetter.hom (v.pos i.elt.1)) - D.map (i.toLetter.hom (v.neg i.elt.1))) i x).symm

theorem vertexMapTensor_kill_app {S : Set X} (h : Disjoint v.ends S) (D : LetterModule X I F)
    (c : LetterContent X I) : ((vertexMapTensor v).app ((killEnds S).obj D)).app c =
      ((vertexMapTensor v).app D).app c := by
  rw [vertexMapTensor_app_app v D]
  refine (vertexMapTensor_app_app v ((killEnds S).obj D) c).trans ?_
  have hS (i : (letterFamily X I v.index).Index c) {y : X} (hy : y ∈ v.ends) :
      ((killEnds S).obj D).map (i.toLetter.hom y) = D.map (i.toLetter.hom y) :=
    killEnds_obj_map _ fun z hz =>
      ite_eq_right fun h' : z = y => Set.disjoint_left.1 h hy (h' ▸ hz)
  have h1 : (fun i : (letterFamily X I v.index).Index c =>
      ((killEnds S).obj D).map (i.toLetter.hom (v.pos i.elt.1)) -
        ((killEnds S).obj D).map (i.toLetter.hom (v.neg i.elt.1))) =
      fun i => D.map (i.toLetter.hom (v.pos i.elt.1)) - D.map (i.toLetter.hom (v.neg i.elt.1)) :=
    funext fun i => congrArg₂ (· - ·) (hS i (v.pos_mem _)) (hS i (v.neg_mem _))
  exact congrArg (descLinear _ D) h1

/-- The vertex map commutes with `killEnds S`. -/
def vertexCommuteKillAux {S : Set X} (h : Disjoint v.ends S) :
    NatCommute (vertexMapTensor (I := I) (F := F) v) (killEnds S) :=
  .ofComp (killTensorIso (Set.disjoint_empty _)) (killKillIso S v.ends) fun D =>
    NatTrans.ext (funext fun c => (Category.comp_id _).trans ((vertexMapTensor_kill_app h D c).trans
      ((congrArg (· ≫ ((vertexMapTensor v).app D).app c) (Category.comp_id (𝟙 _))).trans
        (Category.id_comp _)).symm))

/-- **The vertex map commutes with `killEnds S`** if the ends in `S` are not ends at `v`. -/
def vertexCommuteKill {S : Set X} (h : Disjoint v.ends S) :
    NatCommute (vertexMap (I := I) (F := F) v) (killEnds S) :=
  (vertexCommuteKillAux h).ofIsoNat
    (vertexSourceIso v) (Iso.refl _) (vertexSourceIso_comp v)

/-- **Iterated cones** commute with the functors that commute with the vertex maps. -/
def iteratedConeIso {R : LetterModule X I F ⥤ LetterModule X I F} [R.Additive] :
    ∀ (l : List (ConeDatum X)) (_ : ∀ v ∈ l, NatCommute (vertexMap v) R)
      (C : ChainComplex (LetterModule X I F) ℕ),
      (iteratedCone l).obj ((R.mapHomologicalComplex _).obj C) ≅
        (R.mapHomologicalComplex _).obj ((iteratedCone l).obj C)
  | [], _, _ => Iso.refl _
  | v :: l, h, C => (vertexCone v).mapIso
      (iteratedConeIso l (fun w hw => h w (List.mem_cons_of_mem _ hw)) C) ≪≫
        (h v List.mem_cons_self).natConeIso ((iteratedCone l).obj C)

end VertexMap

end TopComb.GraphAsymptotics
