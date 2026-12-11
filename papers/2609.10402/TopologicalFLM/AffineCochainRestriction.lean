module

public import TopologicalFLM.FaceCupClasses
public import TopologicalFLM.AffineFaceSimplex
public import TopologicalFLM.TupleDifferential

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open CategoryTheory MonoidalCategory TauCeti
open scoped Simplicial
open Height (Sing)
variable {F V : Type} [Field F] [LinearOrder V] {K : AbstractSimplicialComplex V}

abbrev singularCx (F X : Type) [Field F] [TopologicalSpace X] :=
  ((Sing X).chainComplex (RF F)).linearYonedaObj F (RF F)

private theorem faceSet {n : ℕ} (v : Fin (n+1) → V) :
    (List.ofFn v).toFinset = Finset.univ.image v := by
  ext x;simp only [List.mem_toFinset,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]

private theorem subtuple {n m : ℕ} (v : Fin (n+1) → V) (h : Finset.univ.image v ∈ K) (u : Fin (m+1) → Fin (n+1)) :
    Finset.univ.image (fun j => v (u j)) ∈ K :=
  K.isRelLowerSet_faces.mem_of_le h
    (by intro a ha;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha;exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (Finset.univ_nonempty.image _)

def vertices {n : ℕ} (w : List V) (h : w.length=n+1) (i : Fin (n+1)) := w.get (i.cast h.symm)

omit [LinearOrder V] in
private theorem list_vertices {n : ℕ} (w : List V) (h : w.length=n+1) :
    List.ofFn (vertices w h) = w := by
  apply List.ext_getElem (by simp [h]);intro i hi hj;rw [List.getElem_ofFn];rfl

/-- Evaluation of a genuine singular cochain on each affine face of the finite table. -/
def pullWord (n : ℕ) (f : (singularCx F K.Realization).X n) (w : List V) : F := by
  classical
  exact if h : w.length=n+1 ∧ w.toFinset ∈ K then
    cochainValuesEquiv F (RF F) (Sing K.Realization) n f
      (Sheets.affine (vertices w h.1) (by rw [← faceSet,list_vertices];exact h.2))
  else 0

private theorem simplex_congr {n : ℕ} {v u : Fin (n+1) → V} (e : v=u)
    {h : Finset.univ.image v ∈ K} {h' : Finset.univ.image u ∈ K} : Sheets.affine v h = Sheets.affine u h' := by subst u;rfl

theorem pull_ofFn (n : ℕ) (f : (singularCx F K.Realization).X n) (v : Fin (n+1) → V)
    (hv : Finset.univ.image v ∈ K) :
    pullWord n f (List.ofFn v) = cochainValuesEquiv F (RF F) (Sing K.Realization) n f (Sheets.affine v hv) := by
  have h : (List.ofFn v).length=n+1 ∧ (List.ofFn v).toFinset ∈ K := ⟨List.length_ofFn,faceSet v ▸ hv⟩
  rw [pullWord,dite_eq_left h]
  have hvv : vertices (List.ofFn v) h.1 = v := by
    funext i;unfold vertices;rw [List.get_eq_getElem,List.getElem_ofFn];rfl
  exact congrArg (cochainValuesEquiv F (RF F) (Sing K.Realization) n f) (simplex_congr hvv)

omit [LinearOrder V] in
private theorem delete_tuple {m : ℕ} (f : List V → F) (v : Fin (m+1) → V) :
    delta f (List.ofFn v) = ∑ i : Fin (m+1), (-1:F)^i.val * f (List.ofFn (fun j => v (i.succAbove j))) := by
  unfold delta
  apply Fintype.sum_equiv (finCongr List.length_ofFn)
  intro i
  exact congrArg (fun z => (-1:F)^i.val * f z) (Sheets.Tuples.erase_ofFn v (i.cast List.length_ofFn))

theorem pull_differential (n : ℕ) (f : (singularCx F K.Realization).X n) (w : List V)
    (hl : w.length=n+2) (hw : w.toFinset ∈ K) :
    pullWord (n+1) ((singularCx F K.Realization).d n (n+1) f) w = delta (pullWord n f) w := by
  let v := vertices w hl
  have hv : Finset.univ.image v ∈ K := by rw [← faceSet,list_vertices];exact hw
  conv => lhs;arg 3;rw [← list_vertices w hl]
  conv => rhs;arg 2;rw [← list_vertices w hl]
  rw [pull_ofFn _ _ _ hv,delete_tuple,cochainValuesEquiv_linearYonedaObj_d]
  apply Finset.sum_congr rfl;intro i _
  rw [pull_ofFn _ _ _ (subtuple v hv i.succAbove)]
  have he := Sheets.affine_face v hv (SimplexCategory.δ i) (subtuple v hv i.succAbove)
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  exact congrArg _ (congrArg (cochainValuesEquiv F (RF F) (Sing K.Realization) n f) he)

omit [LinearOrder V] in
private theorem front_tuple (a b : ℕ) (v : Fin (a+b+1) → V) :
    (List.ofFn v).take (a+1) =
      List.ofFn (fun i : Fin (a+1) => v (SimplexCategory.subinterval 0 a (by omega) i)) := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_take,List.getElem_ofFn]
  apply congrArg v;apply Fin.ext;change j = j+0;omega

omit [LinearOrder V] in
private theorem back_tuple (a b : ℕ) (v : Fin (a+b+1) → V) :
    (List.ofFn v).drop a =
      List.ofFn (fun i : Fin (b+1) => v (SimplexCategory.subinterval a b (by omega) i)) := by
  apply List.ext_getElem (by simp;omega)
  intro j h₁ h₂
  simp only [List.getElem_drop,List.getElem_ofFn]
  apply congrArg v;apply Fin.ext;change a+j = j+a;omega

/-- Restriction takes the singular Alexander–Whitney product to the product on face words. -/
theorem pull_cup (a b : ℕ) (f : (singularCx F K.Realization).X a) (g : (singularCx F K.Realization).X b)
    (w : List V) (hl : w.length=a+b+1) (hw : w.toFinset ∈ K) :
    pullWord (a+b) (TauCeti.ChainComplex.cupCochain F ((TopCat.of K.Realization).alexanderWhitneyDiagonal (λ_ (RF F)).inv)
      (λ_ (RF F)).hom a b (a+b) rfl f g) w = cup a (pullWord a f) (pullWord b g) w := by
  let v := vertices w hl
  have hv : Finset.univ.image v ∈ K := by rw [← faceSet,list_vertices];exact hw
  conv => lhs;arg 3;rw [← list_vertices w hl]
  conv => rhs;arg 4;rw [← list_vertices w hl]
  rw [pull_ofFn (K := K) (a+b) (TauCeti.ChainComplex.cupCochain F ((TopCat.of K.Realization).alexanderWhitneyDiagonal (λ_ (RF F)).inv) (λ_ (RF F)).hom a b (a+b) rfl f g) v hv]
  apply (TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal (TopCat.of K.Realization) F a b (a+b) rfl f g (Sheets.affine v hv)).trans
  rw [cup,front_tuple a b,back_tuple a b]
  let front := SimplexCategory.subinterval (n := a+b) 0 a (by omega)
  let back := SimplexCategory.subinterval (n := a+b) a b (by omega)
  have hf := subtuple v hv (fun i => front i)
  have hg := subtuple v hv (fun i => back i)
  rw [pull_ofFn _ _ _ hf,pull_ofFn _ _ _ hg]
  rw [Sheets.affine_face v hv front hf,Sheets.affine_face v hv back hg]

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
