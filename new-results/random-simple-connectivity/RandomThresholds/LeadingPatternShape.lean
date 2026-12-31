import RandomThresholds.PairPatternStats

open Set Finset Function
noncomputable section

namespace RandomThresholds.LeadingPatternShape
open ActualPairPatterns PatternMoments PairPatternStats WitnessTransport
  WitnessForest ActualWitnessPaths ActualLeadingPairs CanonicalWitnessTypes WitnessCounting

variable {K : Type*} (typ : K → DiskType) {k : ℕ}

def slotIndex (q : Fin k → K) : ∀ i, PathSlots typ q i → Fin k
  | .state,x => x
  | .a,x => x.1
  | .b,x => x.1
  | .d,x => x.1

/-- The key of an interior role records its canonical template type and
    exact local vertex; state roles have no additional label. -/
def slotKey (q : Fin k → K) : ∀ i, PathSlots typ q i → Unit ⊕ (Σ h, Role (typ h))
  | .state,_ => Sum.inl ()
  | .a,⟨i,j⟩ => Sum.inr ⟨q i,Sum.inr (Sum.inl j)⟩
  | .b,⟨i,j⟩ => Sum.inr ⟨q i,Sum.inr (Sum.inr (Sum.inl j))⟩
  | .d,⟨i,j⟩ => Sum.inr ⟨q i,Sum.inr (Sum.inr (Sum.inr j))⟩

def Shape (q q' : Fin k → K) (s : Patterns (PairSlots typ q q')) (t : ℕ) : Prop :=
  ∀ i, ∀ x : PathSlots typ q i, ∀ y : PathSlots typ q' i,
    (s i).r (Sum.inl x) (Sum.inr y) ↔
      slotIndex typ q i x = slotIndex typ q' i y ∧
      (slotIndex typ q i x).val<t ∧
      slotKey typ q i x = slotKey typ q' i y

variable (T : ∀ h, BalancedTemplate (typ h)) (hc : CanonicalTypes typ T)
    (q q' : Fin k → K) {N A B D : ℕ}
    (f : Labellings typ q N A B D 1) (g : Labellings typ q' N A B D 1)

include hc

/-- Equality of actual interior labels in a zero-deficit pair is
    precisely equality of their prefix block and their canonical local
    role. This lifts the geometric block equality to the full slot
    equality pattern without an automorphism factor. -/
theorem interior_label_iff (t : ℕ)
    (hstate : ∀ i j : Fin (k+1), actualState typ q f i = actualState typ q' g j ↔
      i.val=j.val ∧ i.val≤t)
    (hmatch : ∀ i j : Fin k,
      ((actualBlock typ T q f i).vertices = (actualBlock typ T q' g j).vertices ∧
       (actualBlock typ T q f i).graph = (actualBlock typ T q' g j).graph) ↔ i.val=j.val ∧ i.val<t)
    (hdis : ∀ i j : Fin k, ¬(i.val=j.val ∧ i.val<t) →
      Disjoint (actualBlock typ T q f i).interior (actualBlock typ T q' g j).interior)
    (i j : Fin k)
    (x : Fin (typ (q i)).a ⊕ (Fin (typ (q i)).b ⊕ Fin (typ (q i)).d))
    (y : Fin (typ (q' j)).a ⊕ (Fin (typ (q' j)).b ⊕ Fin (typ (q' j)).d)) :
    (blockMap typ q f i (Sum.inr x) = blockMap typ q' g j (Sum.inr y)) ↔
       i=j ∧ i.val<t ∧ (⟨q i,Sum.inr x⟩ : Σ h, Role (typ h)) =
          ⟨q' j,Sum.inr y⟩ := by
  have hrole (h : i.val=j.val ∧ i.val<t) :
      ∃ he : q i=q' j, ∀ z, blockMap typ q f i z =
        blockMap typ q' g j (cast (congrArg (fun h => Role (typ h)) he) z) := by
    obtain ⟨hv,hg⟩ := (hmatch i j).mpr h
    apply leading_prefix_roles typ T hc q q' f g i j hv hg
    · exact (hstate i.castSucc j.castSucc).mpr ⟨h.1,(Nat.le_of_lt h.2)⟩
    · exact (hstate i.succ j.succ).mpr ⟨by change i.val+1=j.val+1; omega,by change i.val+1≤t; omega⟩
  constructor
  · intro h
    have hp : i.val=j.val ∧ i.val<t := by
      by_contra hn
      have hx : blockMap typ q f i (Sum.inr x) ∈ (actualBlock typ T q f i).interior := by
        change _ ∈ blockMap typ q f i '' (T (q i)).block.interior
        rw [(T (q i)).interior_eq]
        exact ⟨_,⟨x,rfl⟩,rfl⟩
      have hy : blockMap typ q' g j (Sum.inr y) ∈ (actualBlock typ T q' g j).interior := by
        change _ ∈ blockMap typ q' g j '' (T (q' j)).block.interior
        rw [(T (q' j)).interior_eq]
        exact ⟨_,⟨y,rfl⟩,rfl⟩
      exact Set.disjoint_left.mp (hdis i j hn) hx (h.symm ▸ hy)
    obtain ⟨he,hh⟩ := hrole hp
    have hxy : cast (congrArg (fun h => Role (typ h)) he) (Sum.inr x) = Sum.inr y :=
      (blockMap typ q' g j).injective ((hh (Sum.inr x)).symm.trans h)
    refine ⟨Fin.ext hp.1,hp.2,Sigma.ext he ?_⟩
    exact (cast_heq _ _).symm.trans (heq_of_eq hxy)
  · rintro ⟨rfl,ht,hkey⟩
    obtain ⟨he,hh⟩ := hrole ⟨rfl,ht⟩
    have hx : HEq (Sum.inr x : Role (typ (q i))) (Sum.inr y : Role (typ (q' i))) :=
      (Sigma.mk.inj_iff.mp hkey).2
    have hxy : cast (congrArg (fun h => Role (typ h)) he) (Sum.inr x) = Sum.inr y :=
      eq_of_heq ((cast_heq _ _).trans hx)
    rw [hh,hxy]


/-- Every actual zero-deficit equality pattern has the unique canonical
    prefix identification relation, as a relation on every typed slot. -/
theorem actual_shape (t : ℕ) (s : Patterns (PairSlots typ q q'))
    (hs : kernel _ _ (pairRaw typ q q' f g) = s)
    (hstate : ∀ i j : Fin (k+1), actualState typ q f i = actualState typ q' g j ↔
      i.val=j.val ∧ i.val≤t)
    (hmatch : ∀ i j : Fin k,
      ((actualBlock typ T q f i).vertices = (actualBlock typ T q' g j).vertices ∧
       (actualBlock typ T q f i).graph = (actualBlock typ T q' g j).graph) ↔ i.val=j.val ∧ i.val<t)
    (hdis : ∀ i j : Fin k, ¬(i.val=j.val ∧ i.val<t) →
      Disjoint (actualBlock typ T q f i).interior (actualBlock typ T q' g j).interior) :
    Shape typ q q' s t ∧ (∀ i : Fin k, i.val<t → q i=q' i) := by
  constructor
  · rw [← hs]
    intro field x y
    cases field with
    | state =>
      change f.1 x = g.1 y ↔ x=y ∧ x.val<t ∧ (Sum.inl () : Unit ⊕ (Σ h, Role (typ h))) = Sum.inl ()
      have he : f.1 x = g.1 y ↔ x.val=y.val ∧ x.val+1≤t := by
        have hh := hstate x.succ y.succ
        change (Sum.inl (Sum.inr (f.1 x)) : Pool N A B D) = Sum.inl (Sum.inr (g.1 y)) ↔
          x.val+1=y.val+1 ∧ x.val+1≤t at hh
        rw [Sum.inl.injEq,Sum.inr.injEq] at hh
        omega
      rw [he]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨Fin.ext h1,by omega,rfl⟩
      · rintro ⟨rfl,h2,_⟩
        exact ⟨rfl,by omega⟩
    | a =>
      obtain ⟨i,x⟩ := x
      obtain ⟨j,y⟩ := y
      change f.2.1 (slotEquivA typ q ⟨i,x⟩) = g.2.1 (slotEquivA typ q' ⟨j,y⟩) ↔
        i=j ∧ i.val<t ∧ (Sum.inr ⟨q i,Sum.inr (Sum.inl x)⟩ : Unit ⊕ (Σ h, Role (typ h))) =
          Sum.inr ⟨q' j,Sum.inr (Sum.inl y)⟩
      have hh := interior_label_iff typ T hc q q' f g t hstate hmatch hdis i j (Sum.inl x) (Sum.inl y)
      change (Sum.inr (Sum.inl (f.2.1 (slotEquivA typ q ⟨i,x⟩))) : Pool N A B D) =
        Sum.inr (Sum.inl (g.2.1 (slotEquivA typ q' ⟨j,y⟩))) ↔ _ at hh
      rw [Sum.inr.injEq,Sum.inl.injEq] at hh
      rw [Sum.inr.injEq]
      exact hh
    | b =>
      obtain ⟨i,x⟩ := x
      obtain ⟨j,y⟩ := y
      change f.2.2.1 (slotEquivB typ q ⟨i,x⟩) = g.2.2.1 (slotEquivB typ q' ⟨j,y⟩) ↔
        i=j ∧ i.val<t ∧ (Sum.inr ⟨q i,Sum.inr (Sum.inr (Sum.inl x))⟩ : Unit ⊕ (Σ h, Role (typ h))) =
          Sum.inr ⟨q' j,Sum.inr (Sum.inr (Sum.inl y))⟩
      have hh := interior_label_iff typ T hc q q' f g t hstate hmatch hdis i j
        (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl y))
      change (Sum.inr (Sum.inr (Sum.inl (f.2.2.1 (slotEquivB typ q ⟨i,x⟩)))) : Pool N A B D) =
        Sum.inr (Sum.inr (Sum.inl (g.2.2.1 (slotEquivB typ q' ⟨j,y⟩)))) ↔ _ at hh
      rw [Sum.inr.injEq,Sum.inr.injEq,Sum.inl.injEq] at hh
      rw [Sum.inr.injEq]
      exact hh
    | d =>
      obtain ⟨i,x⟩ := x
      obtain ⟨j,y⟩ := y
      change f.2.2.2 (slotEquivD typ q ⟨i,x⟩) = g.2.2.2 (slotEquivD typ q' ⟨j,y⟩) ↔
        i=j ∧ i.val<t ∧ (Sum.inr ⟨q i,Sum.inr (Sum.inr (Sum.inr x))⟩ : Unit ⊕ (Σ h, Role (typ h))) =
          Sum.inr ⟨q' j,Sum.inr (Sum.inr (Sum.inr y))⟩
      have hh := interior_label_iff typ T hc q q' f g t hstate hmatch hdis i j
        (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inr y))
      change (Sum.inr (Sum.inr (Sum.inr (f.2.2.2 (slotEquivD typ q ⟨i,x⟩)))) : Pool N A B D) =
        Sum.inr (Sum.inr (Sum.inr (g.2.2.2 (slotEquivD typ q' ⟨j,y⟩)))) ↔ _ at hh
      rw [Sum.inr.injEq,Sum.inr.injEq,Sum.inr.injEq] at hh
      rw [Sum.inr.injEq]
      exact hh
  · intro i hi
    obtain ⟨hv,hg⟩ := (hmatch i i).mpr ⟨rfl,hi⟩
    obtain ⟨he,_⟩ := leading_prefix_roles typ T hc q q' f g i i hv hg
      ((hstate i.castSucc i.castSucc).mpr ⟨rfl,hi.le⟩)
      ((hstate i.succ i.succ).mpr ⟨rfl,by change i.val+1≤t; omega⟩)
    exact he

/-- Every admissible zero-deficit abstract equality pattern has a
    canonical prefix shape, independent of how large the label pools are. -/
theorem leading_shape (s : Patterns (PairSlots typ q q'))
    (hs : admissible typ q q' s)
    (he : (stats typ q q' (fun h => (T h).toTemplate) s).mass =
      (stats typ q q' (fun h => (T h).toTemplate) s).e) :
    ∃ t ≤ k, Shape typ q q' s t ∧ ∀ i : Fin k, i.val<t → q i=q' i := by
  obtain ⟨N,A,B,D,f,g,h,t,ht,hstate,hmatch,hdis⟩ := realized_leading_pair typ q q' T s hs he
  exact ⟨t,ht,actual_shape typ T hc q q' f g t s h hstate hmatch hdis⟩

omit hc in
/-- For fixed prefix and type arrays, the admissible shape determines
    the entire equality pattern, not merely its class count. -/
theorem shape_unique (s s' : Patterns (PairSlots typ q q')) (t : ℕ)
    (hs : admissible typ q q' s) (hs' : admissible typ q q' s')
    (h : Shape typ q q' s t) (h' : Shape typ q q' s' t) : s=s' := by
  funext i
  apply Setoid.ext
  rintro (x|x) (y|y)
  · exact ⟨fun hr => (hs i).1 x y hr ▸ (s' i).iseqv.refl _,fun hr => (hs' i).1 x y hr ▸ (s i).iseqv.refl _⟩
  · exact (h i x y).trans (h' i x y).symm
  · exact ⟨fun hr => (s' i).iseqv.symm ((h i y x).trans (h' i y x).symm |>.mp ((s i).iseqv.symm hr)),
      fun hr => (s i).iseqv.symm ((h' i y x).trans (h i y x).symm |>.mp ((s' i).iseqv.symm hr))⟩
  · exact ⟨fun hr => (hs i).2 x y hr ▸ (s' i).iseqv.refl _,fun hr => (hs' i).2 x y hr ▸ (s i).iseqv.refl _⟩


section Count

omit hc in theorem cast_role (A : K → Type) (inj : ∀ h, A h → Role (typ h))
    {u v : K} (he : u=v) (y : A v) :
    cast (congrArg (fun h => Role (typ h)) he) (inj u (cast (congrArg A he.symm) y)) = inj v y := by
  cases he
  rfl


omit hc in
/-- Every right-prefix slot has a matching left slot, because the two
    type arrays agree on the shared prefix. -/
theorem prefix_has_match (s : Patterns (PairSlots typ q q')) (t : ℕ)
    (hsh : Shape typ q q' s t) (hp : ∀ i : Fin k, i.val<t → q i=q' i)
    (field : Field) (y : PathSlots typ q' field) (hy : (slotIndex typ q' field y).val<t) :
    ∃ x : PathSlots typ q field, (s field).r (Sum.inl x) (Sum.inr y) := by
  cases field with
  | state =>
    exact ⟨y,(hsh .state y y).mpr ⟨rfl,hy,rfl⟩⟩
  | a =>
    obtain ⟨i,y⟩ := y
    have he := hp i hy
    let x : Fin (typ (q i)).a := cast (congrArg (fun h => Fin (typ h).a) he.symm) y
    refine ⟨⟨i,x⟩,(hsh .a ⟨i,x⟩ ⟨i,y⟩).mpr ⟨rfl,hy,?_⟩⟩
    change (Sum.inr (⟨q i,Sum.inr (Sum.inl x)⟩ : Σ h, Role (typ h)) : Unit ⊕ _) =
      Sum.inr ⟨q' i,Sum.inr (Sum.inl y)⟩
    apply congrArg Sum.inr
    apply Sigma.ext he
    exact (cast_heq _ _).symm.trans (by
      have hh : cast (congrArg (fun h => Role (typ h)) he) (Sum.inr (Sum.inl x)) =
          (Sum.inr (Sum.inl y) : Role (typ (q' i))) := by
        exact cast_role typ (fun h => Fin (typ h).a) (fun _ j => Sum.inr (Sum.inl j)) he y
      exact heq_of_eq hh)
  | b =>
    obtain ⟨i,y⟩ := y
    have he := hp i hy
    let x : Fin (typ (q i)).b := cast (congrArg (fun h => Fin (typ h).b) he.symm) y
    refine ⟨⟨i,x⟩,(hsh .b ⟨i,x⟩ ⟨i,y⟩).mpr ⟨rfl,hy,?_⟩⟩
    change (Sum.inr (⟨q i,Sum.inr (Sum.inr (Sum.inl x))⟩ : Σ h, Role (typ h)) : Unit ⊕ _) =
      Sum.inr ⟨q' i,Sum.inr (Sum.inr (Sum.inl y))⟩
    apply congrArg Sum.inr
    apply Sigma.ext he
    exact (cast_heq _ _).symm.trans (by
      have hh : cast (congrArg (fun h => Role (typ h)) he) (Sum.inr (Sum.inr (Sum.inl x))) =
          (Sum.inr (Sum.inr (Sum.inl y)) : Role (typ (q' i))) := by
        exact cast_role typ (fun h => Fin (typ h).b) (fun _ j => Sum.inr (Sum.inr (Sum.inl j))) he y
      exact heq_of_eq hh)
  | d =>
    obtain ⟨i,y⟩ := y
    have he := hp i hy
    let x : Fin (typ (q i)).d := cast (congrArg (fun h => Fin (typ h).d) he.symm) y
    refine ⟨⟨i,x⟩,(hsh .d ⟨i,x⟩ ⟨i,y⟩).mpr ⟨rfl,hy,?_⟩⟩
    change (Sum.inr (⟨q i,Sum.inr (Sum.inr (Sum.inr x))⟩ : Σ h, Role (typ h)) : Unit ⊕ _) =
      Sum.inr ⟨q' i,Sum.inr (Sum.inr (Sum.inr y))⟩
    apply congrArg Sum.inr
    apply Sigma.ext he
    exact (cast_heq _ _).symm.trans (by
      have hh : cast (congrArg (fun h => Role (typ h)) he) (Sum.inr (Sum.inr (Sum.inr x))) =
          (Sum.inr (Sum.inr (Sum.inr y)) : Role (typ (q' i))) := by
        exact cast_role typ (fun h => Fin (typ h).d) (fun _ j => Sum.inr (Sum.inr (Sum.inr j))) he y
      exact heq_of_eq hh)

omit hc in
/-- Canonical representatives of pattern classes: every left slot
    and every right slot after the common prefix, with no repeats. -/
def classRepEquiv (s : Patterns (PairSlots typ q q')) (t : ℕ)
    (hs : admissible typ q q' s) (hsh : Shape typ q q' s t)
    (hp : ∀ i : Fin k, i.val<t → q i=q' i) (field : Field) :
    (PathSlots typ q field ⊕ {y : PathSlots typ q' field // t≤(slotIndex typ q' field y).val}) ≃
      Quotient (s field) := by
  let f : (PathSlots typ q field ⊕ {y : PathSlots typ q' field // t≤(slotIndex typ q' field y).val}) →
    Quotient (s field) :=
      Sum.elim (fun x => Quotient.mk (s field) (Sum.inl x))
        (fun y => Quotient.mk (s field) (Sum.inr y.val))
  apply Equiv.ofBijective f
  constructor
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl ((hs field).1 x y (Quotient.exact h))
    · have hh := (hsh field x y.val).mp (Quotient.exact h)
      have h' := y.property
      rw [← hh.1] at h'
      exact False.elim (Nat.not_lt_of_ge h' hh.2.1)
    · have hh := (hsh field y x.val).mp ((s field).iseqv.symm (Quotient.exact h))
      have h' := x.property
      rw [← hh.1] at h'
      exact False.elim (Nat.not_lt_of_ge h' hh.2.1)
    · exact congrArg Sum.inr (Subtype.ext ((hs field).2 x.val y.val (Quotient.exact h)))
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      cases x with
      | inl x => exact ⟨Sum.inl x,rfl⟩
      | inr y =>
        by_cases h : (slotIndex typ q' field y).val<t
        · obtain ⟨x,hx⟩ := prefix_has_match typ q q' s t hsh hp field y h
          exact ⟨Sum.inl x,Quotient.sound hx⟩
        · exact ⟨Sum.inr ⟨y,by omega⟩,rfl⟩

omit hc in
theorem class_card (s : Patterns (PairSlots typ q q')) (t : ℕ)
    (hs : admissible typ q q' s) (hsh : Shape typ q q' s t)
    (hp : ∀ i : Fin k, i.val<t → q i=q' i) (field : Field) :
    Fintype.card (Quotient (s field)) =
      Fintype.card (PathSlots typ q field) +
        Fintype.card {y : PathSlots typ q' field // t≤(slotIndex typ q' field y).val} := by
  classical
  rw [← Fintype.card_congr (classRepEquiv typ q q' s t hs hsh hp field),Fintype.card_sum]

end Count

end RandomThresholds.LeadingPatternShape
