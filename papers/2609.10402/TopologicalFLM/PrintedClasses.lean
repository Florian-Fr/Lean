module

public import TopologicalFLM.SingularFaceIsomorphism
public import TopologicalFLM.VerifiedSingularAlgebra

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Table Module
section Generic
variable {F C : Type} [Field F] {A B : Table F} {r D : ℕ} {o : Ops F C}

/-- `Presentation.original` for a prescribed reading `w` of the columns: the basis of the
original algebra maps to the classes that `w` assigns to the printed columns. -/
theorem original_of_reads {t : A.Hom B} (hi : ∀ k d, Function.Bijective (t.induced r k d))
    (hu : A.Unital) (hB : B.Unital) (w : Reads B o D) (hp : 0 < D) (ht : A.Truncates r D) :
    ∃ b : BasisFamily A r (o.answer r D),
      (∀ d i, t.f d (b d i).val = w.v d (getCol (o.answer r D) i)) ∧ ProductLaw b o := by
  classical
  have hT := Hom.truncation t ht (fun d => (hi _ d).2)
  let g := o.answer r D
  have hb (d : ℕ) : sp w.v d (get g 1 d) = B.space r 1 d ∧ independent w.v d (get g 1 d) := by
    by_cases e : d ≤ D
    · exact w.basis 1 d le_rfl hp e
    have z : B.space r 1 d = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      exact hT d (by omega) _ hx
    have emp : get g 1 d = [] := by simp [get,e]
    have hs : vectors w.v d [] = ∅ := by ext;simp [vectors]
    rw [z,emp]
    have : IsEmpty (Fin ([] : List C).length) := Fin.isEmpty
    exact ⟨by simp [sp,hs],linearIndependent_empty_type⟩
  have hq := w.entries hB hp hT
  choose b hb' using reads_basis w hb
  let e d := LinearEquiv.ofBijective (t.induced r 1 d) (hi 1 d)
  let u : BasisFamily A r g := fun d => (b d).map (e d).symm
  have hm (d) (i : Slot g d) : t.f d (u d i).val = w.v d (getCol g i) := by
    change (e d (u d i)).val = _
    rw [show u d i = (e d).symm (b d i) by simp [u],LinearEquiv.apply_symm_apply,hb']
  refine ⟨u,hm,fun a b i j => ?_⟩
  let v := A.mul (a+b) a b (u a i).val (u b j).val
  have hv : v ∈ A.space r 1 (a+b) := Table.Part.closed hu rfl (u a i).2 (u b j).2
  let c := o.entry g a b (getCol g i) (getCol g j)
  let x := ∑ l : Slot g (a+b),c l • (u (a+b) l).val
  have hx : x ∈ A.space r 1 (a+b) := Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (u (a+b) l).2)
  have he : t.induced r 1 (a+b) ⟨x,hx⟩ = t.induced r 1 (a+b) ⟨v,hv⟩ := by
    apply Subtype.ext
    change t.f _ x = t.f _ v
    simp only [x,v,map_sum,map_smul,t.mul,hm]
    exact hq a b (slot_degree a i) (slot_degree b j) _ (List.get_mem _ i) _ (List.get_mem _ j)
  exact congrArg Subtype.val ((hi 1 _).1 he)

end Generic

namespace TapeMachine.OrderedFaces
open CategoryTheory TauCeti FieldMatrix
open Height (Sing)
attribute [local instance 1500] ModuleCat.instLinear
variable {F V : Type} [Field F] {K : AbstractSimplicialComplex V}

/-- The affine simplex of a vertex tuple does not depend on the linear order on V, which
only decides equality. -/
theorem affine_order (o₁ o₂ : LinearOrder V) {n : ℕ} (v : Fin (n+1) → V)
    (h₁ : @Finset.image _ _ o₁.toDecidableEq v Finset.univ ∈ K)
    (h₂ : @Finset.image _ _ o₂.toDecidableEq v Finset.univ ∈ K) :
    @Sheets.affine V o₁ K n v h₁ = @Sheets.affine V o₂ K n v h₂ := by
  apply ((TopCat.of K.Realization).toSSetObjEquiv _).injective
  ext z : 1
  apply Subtype.ext
  rw [@Sheets.affine_weights V o₁,@Sheets.affine_weights V o₂]

theorem pull_order (o₁ o₂ : LinearOrder V) (n : ℕ) (f : (singularCx F K.Realization).X n) (w : List V) :
    @pullWord F V _ o₁ K n f w = @pullWord F V _ o₂ K n f w := by
  have e : o₁.toDecidableEq = o₂.toDecidableEq := Subsingleton.elim _ _
  unfold pullWord
  split_ifs with h₁ h₂ h₂
  · exact congrArg _ (affine_order o₁ o₂ _ _ _)
  · exact absurd (by convert h₁ using 3) h₂
  · exact absurd (by convert h₂ using 3) h₁
  · rfl

/-- The affine simplex of a face of a skeleton, mapped into |K|, is the affine simplex of
the same face of K. -/
theorem affine_skeleton [LinearOrder V] (m : ℕ) {n : ℕ} (v : Fin (n+1) → V)
    (h : Finset.univ.image v ∈ K.skeleton m) (h' : Finset.univ.image v ∈ K) :
    (TopCat.toSSet.map (TopCat.ofHom (inclusion K m))).app _ (Sheets.affine (K := K.skeleton m) v h) =
      Sheets.affine (K := K) v h' := by
  apply ((TopCat.of K.Realization).toSSetObjEquiv _).injective
  ext z : 1
  apply Subtype.ext
  rw [Sheets.affine_weights,TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,ContinuousMap.comp_apply]
  change ((inclusion K m) _ : V →₀ ℝ) = _
  rw [inclusion,ContinuousMap.coe_mk,AbstractSimplicialComplex.realizationMap_val,Sheets.affine_weights]

/-- Restricting a singular cochain to the realization of a skeleton does not change its
values on the affine simplices of the skeleton. -/
theorem pull_skeleton [LinearOrder V] (m n : ℕ) (f : (singularCx F K.Realization).X n) (w : List V)
    (hw : w.toFinset ∈ K.skeleton m) :
    pullWord (K := K.skeleton m) n
      ((TopCat.singularCochainComplexMap (R := RF F) (k := F) (M := RF F)
        (TopCat.ofHom (inclusion K m))).f n f) w = pullWord (K := K) n f w := by
  have hK : w.toFinset ∈ K := K.skeleton_le m hw
  unfold pullWord
  split_ifs with h₁ h₂ h₂
  · exact (cochainValuesEquiv_chainComplexMap F (RF F) _ _ n f _).trans
      (congrArg _ (affine_skeleton m _ _ _))
  · exact absurd ⟨h₁.1,hK⟩ h₂
  · exact absurd ⟨h₂.1,hw⟩ h₁
  · rfl

/-- The face class of the restriction of a singular class to a skeleton, computed by
evaluating a representing cocycle of |K| on the affine simplices of the listed faces. -/
theorem faces_restrict [Fintype V] [LinearOrder V] (m : ℕ) {ws : Facets V}
    (P : OrderedPresentation ws (K.skeleton m)) (d : ℕ) (ζ : (singularCx F K.Realization).cycles d) :
    (singularToFaces ws P.presentation P.carried d
      (restrict (inclusion K m) F d ((singularCx F K.Realization).homologyπ d ζ))).val =
      (B F ws d).mkQ (wordVec ws d (pullWord (K := K) d ((singularCx F K.Realization).iCycles d ζ))) := by
  let φ := TopCat.singularCochainComplexMap (R := RF F) (k := F) (M := RF F) (TopCat.ofHom (inclusion K m))
  have e : restrict (inclusion K m) F d ((singularCx F K.Realization).homologyπ d ζ) =
      (singularCx F (K.skeleton m).Realization).homologyπ d (HomologicalComplex.cyclesMap φ d ζ) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ d) ζ
  rw [e,singularToFaces_π]
  change (B F ws d).mkQ (pullCochain ws d _) = _
  congr 1
  funext j
  change wordVec ws d _ j = wordVec ws d _ j
  simp only [wordVec,read_map]
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  have hw := mem_level.mp (List.get_mem (level ws d) j)
  exact pull_skeleton m d _ _ (P.carried _ hw.1)

section Coboundary
variable {A : Type} [DecidableEq A] {fs : List (List A)}

/-- A face cochain in the coboundary space is the coboundary of a function on words
that vanishes on the empty word. -/
theorem coboundary_values {d : ℕ} {f : List A → F} (hx : wordVec fs d f ∈ B F fs d) :
    ∃ p : List A → F, p [] = 0 ∧ ∀ w ∈ level fs d, f w = delta p w := by
  cases d with
  | zero =>
    have eq : B F fs 0 = ⊥ := by simp [B,incoming,lower,FieldMatrix.space_nil]
    rw [eq,Submodule.mem_bot] at hx
    refine ⟨0,rfl,fun w hw => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
    rw [show delta (0 : List A → F) _ = 0 by simp [delta]]
    exact (read_map f j).symm.trans (congrFun hx j)
  | succ d =>
    obtain ⟨c,hc⟩ := (boundaries_iff ..).mp hx
    refine ⟨eval (level fs d) c,?_,fun w hw => ?_⟩
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hl := (mem_level.mp (List.get_mem (level fs d) i)).2
      have hne : (level fs d)[i.val] ≠ [] := fun e => by
        rw [List.get_eq_getElem,e] at hl;simp at hl
      simp [ind,hne]
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
    exact ((hc j).trans (read_map ..)).symm

omit [DecidableEq A] in
theorem wordVec_sub (d : ℕ) (f g : List A → F) :
    wordVec fs d (fun w => f w - g w) = wordVec fs d f - wordVec fs d g := by
  funext j;simp only [wordVec,read_map,Pi.sub_apply]

theorem wordVec_value (h : Presentation fs) (d : ℕ) (v : List F) :
    wordVec fs d (value (level fs d) v) = FieldMatrix.read _ v := by
  funext j
  rw [wordVec,read_map,value_eq,eval_get _ (level_nodup h d)]

end Coboundary

/-- A singular class whose restriction to a skeleton has the face class of the expanded
column `c` is represented by a cocycle of |K| whose values on the affine simplices of the
listed faces are those of the expanded column, up to a face coboundary. -/
theorem column_class [DecidableEq F] [Fintype V] [LinearOrder V] (m : ℕ) {ws : Facets V}
    (P : OrderedPresentation ws (K.skeleton m)) (d : ℕ) (y : HF F K.Realization d) (c : List F)
    (hy : singularToFaces ws P.presentation P.carried d (restrict (inclusion K m) F d y) =
      classOf ws d _ (representative_cycle ws d c)) :
    ∃ ζ : (singularCx F K.Realization).cycles d, (singularCx F K.Realization).homologyπ d ζ = y ∧
      ∃ p : List V → F, p [] = 0 ∧ ∀ w ∈ level ws d,
        pullWord (K := K) d ((singularCx F K.Realization).iCycles d ζ) w =
          value (level ws d) (representative ws d c) w + delta p w := by
  obtain ⟨ζ,rfl⟩ := (singularCx F K.Realization).moduleCat_homologyπ_surjective d y
  refine ⟨ζ,rfl,?_⟩
  have e := (faces_restrict m P d ζ).symm.trans (congrArg Subtype.val hy)
  change _ = (B F ws d).mkQ _ at e
  rw [← wordVec_value P.presentation,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,← wordVec_sub] at e
  obtain ⟨p,hp,hw⟩ := coboundary_values e
  exact ⟨p,hp,fun w hw' => by rw [← hw w hw'];ring⟩

/-- The value of a singular n-cochain of |K| on the affine simplex whose vertices are the
entries of the word w, in this order; zero unless w lists the vertices of an n-face. The
linear order on V only decides equality and does not affect the value (`pull_order`). -/
def affineValue [Fintype V] (n : ℕ) (f : (singularCx F K.Realization).X n) (w : List V) : F :=
  @pullWord F V _ (LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective) K n f w

variable [DecidableEq F]
theorem representative_map {U : Type} [DecidableEq U] {e : U → Label} (he : Function.Injective e)
    (s : List (List U)) (d : ℕ) (x : List F) :
    representative (labeled e s) d x = representative s d x := by
  unfold representative
  rw [basisFaces_map e he,faceWidth,level_map,labeled,List.length_map]

omit [DecidableEq F] in
theorem Reads.cast_v {C : Type} {T : Table F} {o o' : Ops F C} {D : ℕ} (h : o = o') (w : Reads T o D) :
    (cast (congrArg (fun o => Reads T o D) h) w).v = w.v := by subst h;rfl

omit [DecidableEq F] in
theorem getD_ofFn {n : ℕ} (f : Fin n → F) (l : Fin n) : (List.ofFn f).getD l.val 0 = f l := by
  simp [List.getD_eq_getElem?_getD]

/-- The reading of a column from the singular comparison is the singular class whose face
class is that of the expanded column. -/
theorem singular_reads [Fintype V] [LinearOrder V] {ws : Facets V} (P : OrderedPresentation ws K)
    (D d : ℕ) (x : List F) :
    singularToFaces ws P.presentation P.carried d ((readsOfComparison ws (singularFaceComparison F P) D).v d x) =
      classOf ws d _ (representative_cycle ws d x) := by
  show (LinearEquiv.ofBijective (singularToFaces ws P.presentation P.carried d) (singularToFaces_bijective P d))
      ((LinearEquiv.ofBijective (singularToFaces ws P.presentation P.carried d) (singularToFaces_bijective P d)).symm
        (coordinatesEquiv ws d (read _ x))) = _
  rw [LinearEquiv.apply_symm_apply,coordinates_class]

/-- A printed column `c` in degree d names the class `x`: some singular cocycle of |K|
representing `x` takes, on the affine simplex of every listed d-face with its vertices in
the listed order, the value of the column expanded by `representative`, up to the
coboundary of a function on words that vanishes on the empty word. -/
def Represents {V : Type} [Fintype V] {K : AbstractSimplicialComplex V} (e : V → Label) (xs : Raw)
    (d : ℕ) (x : HF F K.Realization d) (c : List F) : Prop :=
  ∃ ζ : (singularCx F K.Realization).cycles d, (singularCx F K.Realization).homologyπ d ζ = x ∧
    ∃ p : List V → F, p [] = 0 ∧ ∀ w : List V, w.map e ∈ level xs d →
      affineValue d ((singularCx F K.Realization).iCycles d ζ) w =
        value (level xs d) (representative xs d c) (w.map e) + delta p w

/-- What the printed columns mean. The output lists the faces of the (D+1)-skeleton of K
as words of labels, where D is the printed degree bound. There is a basis `b` of the
generated algebra on |K| in which the printed structure constants are the products, and
each `b d i` is the class named by the printed column `i` in degree d. By
`represents_unique` a column names at most one class. -/
def NamesClasses {V : Type} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)
    (e : V → Label) (r : ℕ) (z : Output F) : Prop :=
  Lists (K.skeleton (z.1.2.d+1)) e (decodeFaces z.1.1) ∧ Simple (decodeFaces z.1.1) ∧
  ∃ b : BasisFamily (coho (canonicalUnit F K.Realization)) r z.1.2.grid,
    (∀ a d (i : Slot z.1.2.grid a) (j : Slot z.1.2.grid d),
      ∑ l : Slot z.1.2.grid (a+d), (printed z a d i.val j.val).getD l.val 0 • (b (a+d) l).val =
        (coho (canonicalUnit F K.Realization)).mul (a+d) a d (b a i).val (b d j).val) ∧
    ∀ d (i : Slot z.1.2.grid d), Represents e (decodeFaces z.1.1) d (b d i).val (getCol z.1.2.grid i)

theorem names_classes [Fintype F] [Wire F] (faith : Faithful F) (r : ℕ) (hr : 1 ≤ r)
    {V : Type} [Fintype V] [dec : DecidableEq V] {K : AbstractSimplicialComplex V}
    (hn : 2 ≤ Fintype.card V) (e : V → Label) (he : Function.Injective e) (fs : Facets V)
    (hp : Presents K fs) :
    NamesClasses K e r (facetRing (faceRingOfPositive faith (positiveDetection F)).ordinaryKit.toLinearKit
      r (ringInput e fs)) := by
  let L := size (ringInput e fs)
  let D := depth (coeff r) L
  let xs := normalize (words (labeled e fs) D)
  let z := facetRing (faceRingOfPositive faith (positiveDetection F)).ordinaryKit.toLinearKit r (ringInput e fs)
  let o := faceOps F (decodeFaces (encodeFaces xs))
  change Lists (K.skeleton (D+1)) e (decodeFaces (encodeFaces xs)) ∧ Simple (decodeFaces (encodeFaces xs)) ∧
    ∃ b : BasisFamily (coho (canonicalUnit F K.Realization)) r (o.answer r D),
    (∀ a d (i : Slot (o.answer r D) a) (j : Slot (o.answer r D) d),
      ∑ l : Slot (o.answer r D) (a+d), (printed z a d i.val j.val).getD l.val 0 • (b (a+d) l).val =
        (coho (canonicalUnit F K.Realization)).mul (a+d) a d (b a i).val (b d j).val) ∧
    ∀ d (i : Slot (o.answer r D) d),
      Represents e (decodeFaces (encodeFaces xs)) d (b d i).val (getCol (o.answer r D) i)
  have hL : Fintype.card V ≤ L := (input_bounds K e fs hp ([] : EmptyHeader)).1
  obtain ⟨hb,hg⟩ := enough r _ _ hn hL
  have hl : Lists (K.skeleton (D+1)) e xs := (lists_words K e fs hp D).normalize he
  have hx : decodeFaces (encodeFaces xs) = xs := decode_encode xs
  obtain ⟨ws,hws,full⟩ := id hl
  obtain ⟨ord,P⟩ := inputVertexOrder e he ws full (hws ▸ simple_norm _)
  have hc : restrict (inclusion K (D+1)) F 0 (canonicalUnit F K.Realization) =
      canonicalUnit F (K.skeleton (D+1)).Realization :=
    TopCat.singularCohomologyMap_homologyπ_constSingularCocycle (TopCat.ofHom (inclusion K (D+1))) F (𝟙 (RF F))
  let t := morph (inclusion K (D+1)) (canonicalUnit F K.Realization) _ hc
  have hi : ∀ k d, Function.Bijective (t.induced r k d) := by
    have key : ∀ v (h : restrict (inclusion K (D+1)) F 0 (canonicalUnit F K.Realization) = v) k d,
        Function.Bijective ((morph (inclusion K (D+1)) _ v h).induced r k d) := by
      intro v h;subst h;exact ring_reduction K _ r L hn hL
    exact key _ hc
  have hd : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst hd
  let w := readsOfComparison ws (singularFaceComparison F P) D
  have ho : faceOps F (decodeFaces (encodeFaces xs)) = faceOps F ws := by rw [hx,← hws,ops_map e he]
  let w' := cast (congrArg (fun o => Reads (coho (canonicalUnit F (K.skeleton (D+1)).Realization)) o D)
    ho.symm) w
  have hw' : w'.v = w.v := Reads.cast_v ho.symm w
  have hD : 0 < D := hr.trans hg
  have hT : (coho (canonicalUnit F K.Realization)).Truncates r D :=
    fun d hd => truncation K _ r hn d (hb.trans_lt hd)
  obtain ⟨b,hm,hq⟩ := original_of_reads (t := t) hi (canonicalUnit_unital F _) (canonicalUnit_unital F _) w' hD hT
  rw [hw'] at hm
  refine ⟨by rw [hx];exact hl,by rw [hx];exact simple_norm _,b,fun a d i j => ?_,fun d i => ?_⟩
  · rw [printed_eq _ z rfl a d i j]
    exact Eq.trans (Finset.sum_congr rfl fun l _ => congrArg (· • _) (getD_ofFn _ l)) (hq a d i j)
  have hy : singularToFaces ws P.presentation P.carried d (restrict (inclusion K (D+1)) F d (b d i).val) =
      classOf ws d _ (representative_cycle ws d (getCol _ i)) := by
    have h := hm d i
    change restrict (inclusion K (D+1)) F d (b d i).val = _ at h
    rw [h]
    exact singular_reads P D d _
  obtain ⟨ζ,hζ,p,hp0,hw⟩ := column_class (D+1) P d _ _ hy
  refine ⟨ζ,hζ,p,hp0,fun u hu => ?_⟩
  have e1 : level (decodeFaces (encodeFaces xs)) d = labeled e (level ws d) := by rw [hx,← hws,level_map]
  have e2 : representative (decodeFaces (encodeFaces xs)) d (getCol _ i) = representative ws d (getCol _ i) := by
    rw [hx,← hws,representative_map he]
  rw [e1] at hu ⊢
  rw [e2]
  have hu' : u ∈ level ws d := by
    obtain ⟨u',hu',eq⟩ := List.mem_map.mp hu
    rwa [← List.map_injective_iff.mpr he eq]
  rw [affineValue,pull_order _ ord,hw u hu',value_map e he]

/-- A column names at most one class in each degree up to the skeleton bound: a class of
|K| in degree d ≤ D is determined by the values of a representing cocycle on the affine
simplices of the faces of the (D+1)-skeleton, up to face coboundaries. -/
theorem represents_unique {V : Type} [Fintype V] [dec : DecidableEq V] {K : AbstractSimplicialComplex V}
    {e : V → Label} (he : Function.Injective e) {xs : Raw} {D d : ℕ}
    (hl : Lists (K.skeleton (D+1)) e xs) (hs : Simple xs) (hd : d ≤ D)
    {x y : HF F K.Realization d} {c : List F} (hx : Represents e xs d x c) (hy : Represents e xs d y c) :
    x = y := by
  obtain ⟨ws,hws,full⟩ := hl
  obtain ⟨ord,P⟩ := inputVertexOrder e he ws full (hws ▸ hs)
  have hq : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst hq
  obtain ⟨ζ,rfl,p,hp0,hp⟩ := hx
  obtain ⟨ζ',rfl,q,hq0,hq⟩ := hy
  let C := singularCx F K.Realization
  have values (f : C.X d) (g : List V → F)
      (h : ∀ w : List V, w.map e ∈ level xs d → affineValue d f w =
        value (level xs d) (representative xs d c) (w.map e) + delta g w) :
      wordVec ws d (pullWord (K := K) d f) =
        wordVec ws d (fun w => value (level ws d) (representative ws d c) w + delta g w) := by
    funext j
    simp only [wordVec,read_map]
    have hw := List.get_mem (level ws d) j
    have hw' : ((level ws d).get j).map e ∈ level xs d := by
      rw [← hws,level_map];exact List.mem_map_of_mem hw
    rw [← pull_order (LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective) ord,
      ← affineValue,h _ hw',← hws,level_map,representative_map he,value_map e he]
  have hB : wordVec ws d (pullWord (K := K) d (C.iCycles d (ζ - ζ'))) ∈ B F ws d := by
    rw [map_sub]
    change pullCochain ws d (C.iCycles d ζ - C.iCycles d ζ') ∈ _
    rw [map_sub]
    change wordVec ws d (pullWord d (C.iCycles d ζ)) - wordVec ws d (pullWord d (C.iCycles d ζ')) ∈ _
    rw [values _ p hp,values _ q hq,← wordVec_sub]
    have e2 : (fun w => value (level ws d) (representative ws d c) w + delta p w -
        (value (level ws d) (representative ws d c) w + delta q w)) = delta (fun w => p w - q w) := by
      funext w;rw [delta_sub];ring
    rw [e2]
    cases d with
    | zero =>
      have : wordVec ws 0 (delta (fun w => p w - q w)) = 0 := by
        funext j
        simp only [wordVec,read_map]
        obtain ⟨_,hl⟩ := mem_level.mp (List.get_mem (level ws 0) j)
        obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp hl
        rw [hv,delta_cons,delta_nil,hp0,hq0]
        simp
      rw [this];exact Submodule.zero_mem _
    | succ d => exact exact_differential P.presentation d _
  have h0 := faces_restrict (D+1) P d (ζ - ζ')
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hB] at h0
  have h1 : singularToFaces ws P.presentation P.carried d
      (restrict (inclusion K (D+1)) F d (C.homologyπ d (ζ - ζ'))) = 0 := Subtype.ext h0
  rw [← map_zero (singularToFaces ws P.presentation P.carried d)] at h1
  have h2 := (singularToFaces_bijective P d).1 h1
  rw [← map_zero (restrict (inclusion K (D+1)) F d)] at h2
  have h3 := (restriction K d D hd).1 h2
  rw [map_sub,sub_eq_zero] at h3
  exact h3

/-- Theorem 29(2) with the meaning of the printed bases: in addition to
`theorem29_algebra_verified`, the printed column `i` in degree d is the class of an explicit
singular cocycle on |K|, determined by its values on the affine simplices of the listed
faces (`NamesClasses`). -/
theorem theorem29_algebra_classes (F : Type) [Field F] [DecidableEq F] [Fintype F] (r : ℕ) (hr : 1 ≤ r) :
    letI : Wire F := finiteWire F
    Faithful (Output F) ∧ ∃ p k, ∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ (e : V → Label), Function.Injective e → ∀ fs, Presents K fs →
      ∃ z : Output F, Executes p (coeff r) k (ringInput e fs) z ∧
      CorrectRing (linearKit (finiteWire_faithful F)) (canonicalUnit F K.Realization) r z ∧
      Realizes (coho (canonicalUnit F K.Realization)) r z ∧
      Maximum (LengthAt (coho (canonicalUnit F K.Realization)) ((coho (canonicalUnit F K.Realization)).space r 1)) z.2.2 ∧
      (Full (coho (canonicalUnit F K.Realization)) r → Whole (coho (canonicalUnit F K.Realization)) z ∧
        Maximum (LengthAt (coho (canonicalUnit F K.Realization)) (fun _ => ⊤)) z.2.2) ∧
      NamesClasses K e r z := by
  let : Wire F := finiteWire F
  let c := (faceRingOfPositive (finiteWire_faithful F) (positiveDetection F)).ordinaryKit
  obtain ⟨hf,ht,hc⟩ := ring_output_bits c r hr
  obtain ⟨p,k,hp⟩ := ht.executes
  refine ⟨hf,p,k,?_⟩
  intro V _ _ K hn e he fs hs
  obtain ⟨h,j,l⟩ := hc hn _ (canonicalUnit_input K F) e he fs hs
  exact ⟨_,hp _ (hn.trans (input_bounds K e fs hs ([] : EmptyHeader)).1),h,j,j.cup_length,
    fun hg => ⟨l hg,j.full_length hg⟩,names_classes (finiteWire_faithful F) r hr hn e he fs hs⟩

end TapeMachine.OrderedFaces
end TopologicalFLM.Algorithms
