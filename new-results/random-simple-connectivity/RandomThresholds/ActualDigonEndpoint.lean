import RandomThresholds.ActualLMForest
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace RandomThresholds.TriComplex
variable {V E F C : Type} (X : TriComplex V E F) (cls : V → C) [LinearOrder C]

/-- Actual original vertex on the low/high class side of a crossing edge. -/
def crossEndpoint (a : X.CrossEdge cls) (b : Bool) : V :=
  X.endpoint a.val (if cls (X.endpoint a.val false) < cls (X.endpoint a.val true) then b else !b)

theorem crossEndpoint_foldDart (d : Dart E) (hd : cls (X.start d)≠cls (X.finish d)) :
    X.crossEndpoint cls (X.crossOfDart cls d hd) (X.foldDart cls d hd).2=X.start d := by
  rcases d with ⟨e,b⟩
  cases b
  · simp only [crossEndpoint,crossOfDart,foldDart,start,finish,Dart.rev,Bool.not_false]
    split <;> rfl
  · simp only [crossEndpoint,crossOfDart,foldDart,start,finish,Dart.rev,Bool.not_true]
    rcases lt_or_gt_of_ne hd with h|h
    · change cls (X.endpoint e true)<cls (X.endpoint e false) at h
      simp [h,not_lt_of_ge h.le]
    · change cls (X.endpoint e false)<cls (X.endpoint e true) at h
      simp [h,not_lt_of_ge h.le]

theorem crossEndpoint_cls (a : X.CrossEdge cls) (b : Bool) :
    cls (X.crossEndpoint cls a b)=X.foldedEndpoint cls (X.foldEdge cls a) b := by
  cases b <;> rcases lt_or_gt_of_ne a.property with h|h <;>
    simp [crossEndpoint,foldedEndpoint,foldedLow,foldedHigh,foldEdge,crossLow,crossHigh,h,
      not_lt_of_ge h.le,h.le]

/-- If two crossing darts start at the same original vertex and their
folded edge classes have the same low/high label, they choose the same
canonical side. -/
theorem foldDart_side_eq (d d' : Dart E)
    (hd : cls (X.start d)≠cls (X.finish d))
    (hd' : cls (X.start d')≠cls (X.finish d'))
    (hl : (X.foldDart cls d hd).1=(X.foldDart cls d' hd').1)
    (hs : cls (X.start d)=cls (X.start d')) :
    (X.foldDart cls d hd).2=(X.foldDart cls d' hd').2 := by
  have H := (X.foldDart_start cls d hd).trans (hs.trans (X.foldDart_start cls d' hd').symm)
  rw [← hl] at H
  have hinj : Function.Injective (X.foldedEndpoint cls (X.foldDart cls d hd).1) := by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact ((X.foldedEndpoint_ne cls _) h).elim | exact ((X.foldedEndpoint_ne cls _) h.symm).elim
  exact hinj H

/-- Two consecutive crossing sides of a genuine digon match in the
shared original corner, and their other endpoints are identified by
the internal third side. -/
theorem adjacent_cross_map_eq {Z : Type} (m : V → Z) (f : F) (i : Fin 3)
    (ha : cls (X.start (X.boundary f i))≠cls (X.finish (X.boundary f i)))
    (hb : cls (X.start (X.boundary f (i+1)))≠cls (X.finish (X.boundary f (i+1))))
    (hfold : (X.foldDart cls (X.boundary f i) ha).1 =
      (X.foldDart cls (X.boundary f (i+1)) hb).1)
    (hm : m (X.start (X.boundary f (i+2)))=m (X.finish (X.boundary f (i+2)))) :
    ∀ t, m (X.crossEndpoint cls (X.crossOfDart cls (X.boundary f i) ha) t)=
      m (X.crossEndpoint cls (X.crossOfDart cls (X.boundary f (i+1)) hb) t) := by
  let d := X.boundary f i
  let e := X.boundary f (i+1)
  have har : cls (X.start d.rev)≠cls (X.finish d.rev) := by rw [X.start_rev,X.finish_rev]; exact ha.symm
  have hbr : cls (X.start e.rev)≠cls (X.finish e.rev) := by rw [X.start_rev,X.finish_rev]; exact hb.symm
  let a := X.crossOfDart cls d ha
  let b := X.crossOfDart cls e hb
  have hca : X.crossOfDart cls d.rev har=a := by apply Subtype.ext; rfl
  have hcb : X.crossOfDart cls e.rev hbr=b := by apply Subtype.ext; rfl
  have hshared : X.start d.rev=X.start e := X.cyclic f i
  have hside : (X.foldDart cls d.rev har).2=(X.foldDart cls e hb).2 :=
    X.foldDart_side_eq cls d.rev e har hb (by rw [X.foldDart_rev cls d ha har]; exact hfold)
      (congrArg cls hshared)
  have hs₁ := X.crossEndpoint_foldDart cls d.rev har
  have hs₂ := X.crossEndpoint_foldDart cls e hb
  rw [hca,hside] at hs₁
  have hsame : m (X.crossEndpoint cls a (X.foldDart cls e hb).2) =
      m (X.crossEndpoint cls b (X.foldDart cls e hb).2) :=
    congrArg m (hs₁.trans (hshared.trans hs₂.symm))
  have hr₁ := X.crossEndpoint_foldDart cls d ha
  have hr₂ := X.crossEndpoint_foldDart cls e.rev hbr
  have hnot : (X.foldDart cls d ha).2=!(X.foldDart cls e hb).2 := by
    rw [X.foldDart_rev cls d ha har] at hside
    cases h : (X.foldDart cls d ha).2 <;> simp_all [Dart.rev]
  rw [hnot] at hr₁
  rw [hcb,X.foldDart_rev cls e hb hbr] at hr₂
  have hi : (i+1)+1=i+2 := by fin_cases i <;> decide
  have hj : (i+2)+1=i := by fin_cases i <;> decide
  have hend₁ : X.start d=X.finish (X.boundary f (i+2)) := (by simpa [d,hj,start,finish,Dart.rev] using (X.cyclic f (i+2)).symm)
  have hend₂ : X.start e.rev=X.start (X.boundary f (i+2)) := by
    change X.finish (X.boundary f (i+1))=_
    rw [X.finish_boundary_cycle,hi]
  have hother : m (X.crossEndpoint cls a (!(X.foldDart cls e hb).2))=
      m (X.crossEndpoint cls b (!(X.foldDart cls e hb).2)) := by
    change m (X.crossEndpoint cls a (!(X.foldDart cls e hb).2)) =
      m (X.crossEndpoint cls b ((X.foldDart cls e hb).rev.2))
    rw [hr₁,hr₂,hend₁,hend₂]
    exact hm.symm
  intro t
  change m (X.crossEndpoint cls a t)=m (X.crossEndpoint cls b t)
  by_cases ht : t=(X.foldDart cls e hb).2
  · rw [ht]; exact hsame
  · have htn : t=!(X.foldDart cls e hb).2 := by
      cases h : (X.foldDart cls e hb).2 <;> cases t <;> simp_all
    rw [htn]; exact hother

theorem cross_of_boundary_edge (f : F) (i : Fin 3) (a : X.CrossEdge cls)
    (hi : (X.boundary f i).1=a.val) :
    ∃ hd : cls (X.start (X.boundary f i))≠cls (X.finish (X.boundary f i)),
      X.crossOfDart cls (X.boundary f i) hd=a := by
  have hd : cls (X.start (X.boundary f i))≠cls (X.finish (X.boundary f i)) := by
    rcases h : X.boundary f i with ⟨e,b⟩
    rw [h] at hi
    change e=a.val at hi
    subst e
    cases b
    · exact a.property
    · exact a.property.symm
  exact ⟨hd,Subtype.ext hi⟩

/-- A genuine digon's only possible original-label discrepancy is its
actual internal third edge. Identifying its endpoints identifies both
aligned crossing endpoint roles, without charging two tests. -/
theorem digonWitness_map_eq [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F] {Z : Type} (m : V → Z) {f : F} {a b : X.CrossEdge cls}
    (h : X.DigonWitness cls f a b)
    (hm : ∀ k : Fin 3, cls (X.start (X.boundary f k))=cls (X.finish (X.boundary f k)) →
      m (X.start (X.boundary f k))=m (X.finish (X.boundary f k))) :
    ∀ t, m (X.crossEndpoint cls a t)=m (X.crossEndpoint cls b t) := by
  have hfold : X.foldEdge cls a=X.foldEdge cls b :=
    Quotient.sound (Relation.EqvGen.rel _ _ ((X.digonAdj_iff_original_test cls a b).mpr ⟨f,h⟩))
  obtain ⟨_,_,i,j,k,hij,hjk,hik,hi,hj,hk⟩ := h
  obtain ⟨hda,heqa⟩ := X.cross_of_boundary_edge cls f i a hi
  obtain ⟨hdb,heqb⟩ := X.cross_of_boundary_edge cls f j b hj
  have hcycle : (j=i+1 ∧ k=i+2) ∨ (i=j+1 ∧ k=j+2) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases hcycle with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hf : (X.foldDart cls (X.boundary f i) hda).1 =
      (X.foldDart cls (X.boundary f (i+1)) hdb).1 := by
      change X.foldEdge cls (X.crossOfDart cls _ hda) = X.foldEdge cls (X.crossOfDart cls _ hdb)
      rw [heqa,heqb]; exact hfold
    have hh := X.adjacent_cross_map_eq cls m f i hda hdb hf (hm _ hk)
    rw [heqa,heqb] at hh
    exact hh
  · have hf : (X.foldDart cls (X.boundary f j) hdb).1 =
      (X.foldDart cls (X.boundary f (j+1)) hda).1 := by
      change X.foldEdge cls (X.crossOfDart cls _ hdb) = X.foldEdge cls (X.crossOfDart cls _ hda)
      rw [heqb,heqa]; exact hfold.symm
    have hh := X.adjacent_cross_map_eq cls m f j hdb hda hf (hm _ hk)
    rw [heqb,heqa] at hh
    exact fun t => (hh t).symm

theorem crossEndpoint_surj_end (a : X.CrossEdge cls) (b : Bool) :
    ∃ t : Bool, X.crossEndpoint cls a t=X.endpoint a.val b := by
  by_cases h : cls (X.endpoint a.val false)<cls (X.endpoint a.val true)
  · exact ⟨b,by simp [crossEndpoint,h]⟩
  · exact ⟨!b,by cases b <;> simp [crossEndpoint,h]⟩

/-- Every original corner of a digon lies on one of its crossing edges. -/
theorem digon_corner_crossEndpoint [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {f : F} {a b : X.CrossEdge cls} (h : X.DigonWitness cls f a b) (t : Fin 3) :
    (∃ u, X.crossEndpoint cls a u=X.start (X.boundary f t)) ∨
      (∃ u, X.crossEndpoint cls b u=X.start (X.boundary f t)) := by
  obtain ⟨_,_,i,j,k,hij,hjk,hik,hi,hj,hk⟩ := h
  have hh : t=i ∨ t=j ∨ t=i+1 ∨ t=j+1 := by
    fin_cases t <;> fin_cases i <;> fin_cases j <;> simp_all
  rcases hh with ht|ht|ht|ht
  · rw [ht]
    obtain ⟨u,hu⟩ := X.crossEndpoint_surj_end cls a (X.boundary f i).2
    exact Or.inl ⟨u,by rw [hu,← hi]; rfl⟩
  · rw [ht]
    obtain ⟨u,hu⟩ := X.crossEndpoint_surj_end cls b (X.boundary f j).2
    exact Or.inr ⟨u,by rw [hu,← hj]; rfl⟩
  · rw [ht]
    obtain ⟨u,hu⟩ := X.crossEndpoint_surj_end cls a (!(X.boundary f i).2)
    exact Or.inl ⟨u,by rw [hu,← hi]; exact X.cyclic f i⟩
  · rw [ht]
    obtain ⟨u,hu⟩ := X.crossEndpoint_surj_end cls b (!(X.boundary f j).2)
    exact Or.inr ⟨u,by rw [hu,← hj]; exact X.cyclic f j⟩

/-- A genuine digon has precisely one internal side. -/
theorem digon_unique_internal [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F] (g : X.DigonTest cls) :
    ∃! k : Fin 3, cls (X.start (X.boundary g.val k))=cls (X.finish (X.boundary g.val k)) := by
  obtain ⟨_,_,i,j,k,hij,hjk,hik,hi,hj,hk⟩ := X.digonTest_witness cls g
  obtain ⟨hda,heqa⟩ := X.cross_of_boundary_edge cls g.val i _ hi
  obtain ⟨hdb,heqb⟩ := X.cross_of_boundary_edge cls g.val j _ hj
  refine ⟨k,hk,?_⟩
  intro t ht
  have he : t=i ∨ t=j ∨ t=k := by fin_cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases he with rfl|rfl|rfl
  · exact (hda ht).elim
  · exact (hdb ht).elim
  · rfl

end RandomThresholds.TriComplex

