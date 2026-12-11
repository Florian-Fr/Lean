module

public import TopComb.MW.Main.LMLMarkedFaceShift
public import TopComb.MW.Main.LMLMarkedFace
public import TopComb.Unknot.ColumnPair

@[expose] public section

/-! # A double cross-polytope chart extending a prescribed chart of one full face -/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML.MarkedFace

open UKCollar

variable {n : ℕ}

/-- Graph coordinates on each hemisphere of the suspended cross-polytope. -/
def dome (s : ℝ) (x : Fin n → ℝ) : (Fin n → ℝ) × ℝ := (x,s*(1-l1Norm x))

def domeSet (n : ℕ) (s : ℝ) := dome s '' crossBall n

theorem domePL (s : ℝ) : TauCeti.IsPLOn (@dome n s) (crossBall n) := by
  refine ((isPLOn_id _).prodMk (isPLOn_const_mul
    (isPLOn_add (isPLOn_const' 1 _) (isPLOn_neg (isPLOn_l1Norm _))) s)).congr ?_
  intro _ _
  simp [dome,sub_eq_add_neg]

theorem domeInj (s : ℝ) : Function.Injective (@dome n s) := fun _ _ h => congrArg Prod.fst h

def domeEquiv (n : ℕ) (s : ℝ) : PLEquiv (crossBall n) (domeSet n s) :=
  PLEquiv.ofInjOn' (isCompactPolyhedron_crossBall n) (domePL s) (domeInj s).injOn rfl

private theorem domeEquiv_apply (s : ℝ) (x : crossBall n) :
    ((domeEquiv n s).toHomeomorph x : (Fin n → ℝ) × ℝ) = dome s x.val :=
  PLEquiv.ofInjOn'_apply ..

private theorem dome_agree {x : Fin n → ℝ} (h : x ∈ crossSphere n) : dome 1 x = dome (-1) x := by
  simp [dome,mem_crossSphere.1 h]

theorem suspendedCross_union (n : ℕ) : domeSet n 1 ∪ domeSet n (-1) = suspendedCross n := by
  ext ⟨x,t⟩
  constructor
  · rintro (⟨x,hx,he⟩ | ⟨x,hx,he⟩) <;> rw [← he] <;> change l1Norm x + |_ * (1-l1Norm x)| = 1 <;>
      simp only [abs_mul,abs_neg,abs_one,one_mul,abs_of_nonneg (sub_nonneg.2 (mem_crossBall.1 hx))] <;> ring
  · intro h
    change l1Norm x + |t| = 1 at h
    have hx : x ∈ crossBall n := mem_crossBall.2 (by linarith [abs_nonneg t])
    rcases le_total 0 t with ht|ht
    · left; refine ⟨x,hx,Prod.ext rfl ?_⟩; change 1*(1-l1Norm x)=t
      rw [abs_of_nonneg ht] at h; linarith
    · right; refine ⟨x,hx,Prod.ext rfl ?_⟩; change (-1)*(1-l1Norm x)=t
      rw [abs_of_nonpos ht] at h; linarith

theorem dome_mem_suspended {s : ℝ} (hs : s=1 ∨ s= -1) {x : Fin n → ℝ} (hx : x ∈ crossBall n) :
    dome s x ∈ suspendedCross n := by
  rw [← suspendedCross_union]
  rcases hs with rfl|rfl
  · exact Or.inl ⟨_,hx,rfl⟩
  · exact Or.inr ⟨_,hx,rfl⟩

theorem suspendedCross_compact (n : ℕ) : IsCompactPolyhedron (suspendedCross n) := by
  rw [← suspendedCross_union]
  exact ((domeEquiv n 1).isCompactPolyhedron (isCompactPolyhedron_crossBall _)).union
    ((domeEquiv n (-1)).isCompactPolyhedron (isCompactPolyhedron_crossBall _))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Newman's complement theorem and boundary extension allow the upper chart to be prescribed
at every point. -/
theorem exists_doubleChart {m : ℕ} {S F : Set E} (hS : IsPLSphere (m+1) S)
    (e : PLEquiv (crossBall (m+1)) F) (hFS : F ⊆ S) :
    ∃ Φ : PLEquiv (suspendedCross (m+1)) S, ∀ x : crossBall (m+1),
      (Φ.toHomeomorph ⟨dome 1 x.val,dome_mem_suspended (Or.inl rfl) x.2⟩ : E) = e.toHomeomorph x := by
  let Q := closure (S \ F)
  have hB := isPLBall_crossBall (m+1)
  have hF := hB.of_plEquiv e
  obtain ⟨hQ,bd,inter⟩ := ballComplementStmt (m+1) E S F hS hF hFS
  change IsPLBallE (m+1) Q at hQ
  change plBoundary (m+1) Q = plBoundary (m+1) F at bd
  change Q ∩ F = plBoundary (m+1) F at inter
  let eb := e.restrictPair (plBoundary_subset _ _) (plBoundary_subset _ _) (e.image_plBoundary hB)
  obtain ⟨f,hf⟩ := PLEquiv.exists_extend_plBoundary hB hQ (eb.cast rfl bd.symm)
  have agree (x : Fin (m+1) → ℝ) (hx : x ∈ crossSphere (m+1)) :
      (f.toHomeomorph ⟨x,crossSphere_subset_crossBall hx⟩ : E) = e.toHomeomorph ⟨x,crossSphere_subset_crossBall hx⟩ := by
    have hb : x ∈ plBoundary (m+1) (crossBall (m+1)) := (plBoundary_crossBall _).symm ▸ hx
    rw [hf _ hb,PLEquiv.cast_apply]
    exact e.restrictPair_apply _ _ _ ⟨x,hb⟩
  let a := (domeEquiv (m+1) 1).symm.trans e
  let b := (domeEquiv (m+1) (-1)).symm.trans f
  have pre (s : ℝ) (x : Fin (m+1) → ℝ) (hx : x∈crossBall (m+1)) :
      (domeEquiv (m+1) s).symm.toEquiv ⟨dome s x,⟨_,hx,rfl⟩⟩ = ⟨x,hx⟩ := by
    change (domeEquiv (m+1) s).toHomeomorph.symm _ = _
    apply (domeEquiv (m+1) s).toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (domeEquiv_apply s ⟨x,hx⟩).symm
  obtain ⟨Φ,hΦ,_⟩ := PLEquiv.exists_union
    ((domeEquiv (m+1) 1).isCompactPolyhedron (isCompactPolyhedron_crossBall _))
    ((domeEquiv (m+1) (-1)).isCompactPolyhedron (isCompactPolyhedron_crossBall _)) a b (by
      rintro _ ⟨x,hx,rfl⟩ ⟨u,hu,eq⟩
      have hux : u=x := congrArg Prod.fst eq
      subst u
      have heq : (-1)*(1-l1Norm x) = 1*(1-l1Norm x) := congrArg Prod.snd eq
      have hxS : x∈crossSphere (m+1) := mem_crossSphere.2 (by linarith)
      have px := pre 1 x hx
      have pu := pre (-1) x hu
      have hi : (⟨dome 1 x, ⟨x,hu,eq⟩⟩ : domeSet (m+1) (-1)) = ⟨dome (-1) x,⟨_,hu,rfl⟩⟩ := Subtype.ext eq.symm
      change (e.toHomeomorph _ : E) = f.toHomeomorph _
      rw [px,hi,pu,agree _ hxS]) (by
      intro y hy
      let u := e.toHomeomorph.symm ⟨y,hy.1⟩
      have ey : e.toHomeomorph u = ⟨y,hy.1⟩ := e.toHomeomorph.apply_symm_apply _
      have hu := (e.image_plBoundary hB u).1 (ey ▸ inter.le ⟨hy.2,hy.1⟩)
      rw [plBoundary_crossBall] at hu
      refine ⟨dome 1 u.val,⟨_,u.2,rfl⟩,⟨_,u.2,(dome_agree hu).symm⟩,?_⟩
      change y = e.toHomeomorph _
      rw [pre 1 u.val u.2]
      exact (congrArg Subtype.val ey).symm)
  have uni : F ∪ Q = S := Subset.antisymm
    (union_subset hFS (closure_minimal sdiff_subset hS.isCompact.isClosed)) (fun x hx => by
      by_cases hf : x∈F
      · exact Or.inl hf
      · exact Or.inr (subset_closure ⟨hx,hf⟩))
  refine ⟨Φ.cast (suspendedCross_union _) uni,fun x => ?_⟩
  rw [PLEquiv.cast_apply,hΦ _ ⟨_,x.2,rfl⟩]
  change (e.toHomeomorph _ : E) = e.toHomeomorph x
  rw [pre 1 x.val x.2]

end TopComb.MW.LML.MarkedFace
