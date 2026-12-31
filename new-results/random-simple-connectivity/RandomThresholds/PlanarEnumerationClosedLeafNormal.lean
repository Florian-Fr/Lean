import RandomThresholds.TopologySupportEquiv
namespace RandomThresholds.TriComplex
open Finset
open scoped Classical
noncomputable section
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

omit [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F] in
theorem cap_corner_normal_eq (f : F) (a b : Dart E)
    (ha : X.incident a.1 f) (hb : X.incident b.1 f) (h : X.start a=X.start b) :
    Quotient.mk X.linkSetoid a=Quotient.mk X.linkSetoid b := by
  obtain ⟨i,hi⟩:=ha
  obtain ⟨j,hj⟩:=hb
  have H (c : Dart E) (k : Fin 3) (hk : (X.boundary f k).1=c.1) :
      ∃ l : Fin 3, X.start c=X.start (X.boundary f l) ∧
        Quotient.mk X.linkSetoid c=Quotient.mk X.linkSetoid (X.boundary f l) := by
    by_cases he : X.boundary f k=c
    · exact ⟨k,congrArg X.start he.symm,congrArg (Quotient.mk X.linkSetoid) he.symm⟩
    · have hrev : c=(X.boundary f k).rev := by
        apply Prod.ext
        · exact hk.symm
        · rcases h : X.boundary f k with ⟨e,d⟩
          rcases c with ⟨e',d'⟩
          simp only [h] at hk he ⊢
          cases hk
          cases d <;> cases d' <;> simp_all [Dart.rev]
      exact ⟨k+1,by rw [hrev];exact X.cyclic f k,Quotient.sound
        (.rel _ _ ⟨f,k,hrev,rfl⟩)⟩
  obtain ⟨l,hl,hle⟩:=H a i hi
  obtain ⟨m,hm,hme⟩:=H b j hj
  have he := X.corner_inj f (hl.symm.trans (h.trans hm))
  exact hle.trans (he ▸ hme.symm)

variable (P Q : Set F) (c : F) (R : Set F) (I : Set V)

/-- Conditions of an actual clean cap contraction, only at the level of
which literal faces, edges and vertex labels survive. The normalized
vertex budget is derived, not assumed. -/
structure CapGermData where
  cap_mem : c∈Q
  old_of_new : ∀ e : X.SupportEdge Q, ∃ f∈P,X.incident e.val f
  retained_away : ∀ f∈P,f∉R→f∈Q
  no_interior_new : ∀ e : X.SupportEdge Q,∀ b,X.endpoint e.val b∉I
  interior_old : ∀ v∈I,∃ e : X.SupportEdge P,∃ b,X.endpoint e.val b=v
  dropped_corner : ∀ e : X.SupportEdge P,∀ b,
    (¬∃ f∈Q,X.incident e.val f) → X.endpoint e.val b∉I →
    ∃ d : Dart (X.SupportEdge Q),(X.supportComplex Q).incident d.1 ⟨c,cap_mem⟩ ∧
      X.endpoint d.1.val d.2=X.endpoint e.val b
  patch_retained_cap : ∀ f∈P,f∈R→∀ e : X.SupportEdge Q,X.incident e.val f→X.incident e.val c

variable {P Q c R I}

/-- Replace every old germ at a deleted interior vertex by its actual
interior label, and every surviving or boundary germ by the corresponding
normalized vertex of the capped support. -/
def CapGermData.germMap (D : X.CapGermData P Q c R I) (d : Dart (X.SupportEdge P)) :
    (X.supportComplex Q).NormalVertex ⊕ I :=
  if h : X.endpoint d.1.val d.2∈I then Sum.inr ⟨_,h⟩ else
    if hq : ∃ f∈Q,X.incident d.1.val f then
      Sum.inl ((X.supportComplex Q).normalEndpoint ⟨d.1.val,hq⟩ d.2)
    else Sum.inl (Quotient.mk _ (D.dropped_corner d.1 d.2 hq h).choose)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem CapGermData.germMap_retained (D : X.CapGermData P Q c R I)
    (e : X.SupportEdge Q) (b : Bool) :
    D.germMap X (⟨e.val,D.old_of_new e⟩,b)=
      Sum.inl ((X.supportComplex Q).normalEndpoint e b) := by
  simp [CapGermData.germMap,D.no_interior_new e b,e.property]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem CapGermData.germMap_cap (D : X.CapGermData P Q c R I)
    (d : Dart (X.SupportEdge P)) (h : X.endpoint d.1.val d.2∉I)
    (f : F) (hf : f∈P) (hr : f∈R) (hi : X.incident d.1.val f) :
    ∃ a : Dart (X.SupportEdge Q),
      (X.supportComplex Q).incident a.1 ⟨c,D.cap_mem⟩ ∧
      X.endpoint a.1.val a.2=X.endpoint d.1.val d.2 ∧
      D.germMap X d=Sum.inl (Quotient.mk _ a) := by
  by_cases hq : ∃ f∈Q,X.incident d.1.val f
  · let a : Dart (X.SupportEdge Q) := (⟨d.1.val,hq⟩,d.2)
    have hcap := D.patch_retained_cap f hf hr a.1 hi
    refine ⟨a,?_,rfl,?_⟩
    · obtain ⟨i,hi⟩:=hcap
      exact ⟨i,Subtype.ext hi⟩
    simp [CapGermData.germMap,h,hq,a,normalEndpoint]
    rfl
  · let a := (D.dropped_corner d.1 d.2 hq h).choose
    refine ⟨a,(D.dropped_corner d.1 d.2 hq h).choose_spec.1,
      (D.dropped_corner d.1 d.2 hq h).choose_spec.2,?_⟩
    simp [CapGermData.germMap,h,hq,a]
    rfl

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq F] in
theorem CapGermData.germMap_linkAdj (D : X.CapGermData P Q c R I)
    {a b : Dart (X.SupportEdge P)} (h : (X.supportComplex P).linkAdj a b) :
    D.germMap X a=D.germMap X b := by
  have hab := congrArg Subtype.val ((X.supportComplex P).linkAdj_endpoint h)
  change X.endpoint a.1.val a.2=X.endpoint b.1.val b.2 at hab
  by_cases hi : X.endpoint a.1.val a.2∈I
  · have hj : X.endpoint b.1.val b.2∈I := hab ▸ hi
    simp [CapGermData.germMap,hj,hab]
  · have hj : X.endpoint b.1.val b.2∉I := hab ▸ hi
    obtain ⟨f,j,rfl,rfl⟩:=h
    by_cases hr : f.val∈R
    · let a := ((X.supportComplex P).boundary f j).rev
      let b := (X.supportComplex P).boundary f (j+1)
      have ha : X.incident a.1.val f.val := ⟨j,rfl⟩
      have hb : X.incident b.1.val f.val := ⟨j+1,rfl⟩
      obtain ⟨u,hu,hue,hu'⟩:=D.germMap_cap X a hi f.val f.property hr ha
      obtain ⟨v,hv,hve,hv'⟩:=D.germMap_cap X b hj f.val f.property hr hb
      change D.germMap X a=D.germMap X b
      rw [hu',hv']
      congr 1
      apply (X.supportComplex Q).cap_corner_normal_eq ⟨c,D.cap_mem⟩ u v hu hv
      exact Subtype.ext (hue.trans (hab.trans hve.symm))
    · let g : Q := ⟨f.val,D.retained_away f.val f.property hr⟩
      have ha : ∃ f'∈Q,X.incident ((X.boundary f.val j).1) f' := ⟨g.val,g.property,j,rfl⟩
      have hb : ∃ f'∈Q,X.incident ((X.boundary f.val (j+1)).1) f' := ⟨g.val,g.property,j+1,rfl⟩
      change D.germMap X ((X.supportComplex P).boundary f j).rev =
        D.germMap X ((X.supportComplex P).boundary f (j+1))
      unfold CapGermData.germMap
      rw [dite_eq_right hi,dite_eq_right hj]
      have hh : ∃ f'∈Q,X.incident (((X.supportComplex P).boundary f j).rev.1.val) f' := ha
      have hh' : ∃ f'∈Q,X.incident (((X.supportComplex P).boundary f (j+1)).1.val) f' := hb
      rw [dite_eq_left hh,dite_eq_left hh']
      congr 1
      exact Quotient.sound (.rel _ _ ⟨g,j,rfl,rfl⟩)

/-- The germ map descends to normalized vertices and is surjective onto
the disjoint union of surviving normalized vertices and deleted
interior labels. Hence normalization cannot spoil the density gain. -/
def CapGermData.normalMap (D : X.CapGermData P Q c R I) :
    (X.supportComplex P).NormalVertex→(X.supportComplex Q).NormalVertex⊕I :=
  Quotient.lift (D.germMap X) (fun _ _ h=>by
    induction h with
    | rel _ _ h=>exact D.germMap_linkAdj X h
    | refl=>rfl
    | symm _ _ _ ih=>exact ih.symm
    | trans _ _ _ _ _ ih ih' =>exact ih.trans ih')

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq F] in
theorem CapGermData.normalMap_surj (D : X.CapGermData P Q c R I) :
    Function.Surjective (D.normalMap X) := by
  intro u
  rcases u with u|u
  · induction u using Quotient.inductionOn with
    | _ d =>
      rcases d with ⟨e,b⟩
      exact ⟨Quotient.mk _ (⟨e.val,D.old_of_new e⟩,b),D.germMap_retained X e b⟩
  · obtain ⟨e,b,h⟩:=D.interior_old u.val u.property
    refine ⟨Quotient.mk _ (e,b),?_⟩
    change D.germMap X (e,b)=_
    simp [CapGermData.germMap,h,u.property]

omit [DecidableEq V] [DecidableEq F] in
theorem CapGermData.normal_count (D : X.CapGermData P Q c R I) :
    Nat.card (X.supportComplex Q).NormalVertex + I.ncard≤Nat.card (X.supportComplex P).NormalVertex := by
  let : Finite (X.supportComplex P).NormalVertex :=
    Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
  let : Finite (X.supportComplex Q).NormalVertex :=
    Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
  have h := Nat.card_le_card_of_surjective _ (D.normalMap_surj X)
  rw [Nat.card_sum,Nat.card_coe_set_eq] at h
  exact h

#print axioms CapGermData.normal_count
end
end RandomThresholds.TriComplex
