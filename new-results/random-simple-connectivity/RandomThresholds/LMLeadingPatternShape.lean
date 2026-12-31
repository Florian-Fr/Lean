import RandomThresholds.LMPairStats
open Set Finset Function
open scoped Classical
noncomputable section
namespace RandomThresholds.LMLeadingPatternShape
open LMActualPairPatterns PatternMoments LMPairStats
open LMWitnessForest LMActualPaths LMActualLeadingPairs LMWitnessCounting
variable {K : Type*} (size : K → ℕ) {k : ℕ}

def CanonicalTypes (T : ∀ h,Template (size h)) : Prop :=
  ∀ h h' {V : Type} [Finite V] [DecidableEq V]
    (f : Role (size h) ↪ V) (g : Role (size h') ↪ V),
    (∀ b : Bool,f (Sum.inl b)=g (Sum.inl b)) →
    (∀ i : Fin 2,f (Sum.inr (Sum.inl i))=g (Sum.inr (Sum.inl i))) →
    (T h).tests.image (fun t => t.map f)=(T h').tests.image (fun t => t.map g) →
    ∃ he : h=h',∀ z,f z=g (cast (congrArg (fun h => Role (size h)) he) z)

def slotIndex (q : Fin k→K) : ∀ i,PathSlots size q i→Fin k
  | .state,x => x
  | .interior,x => x.1

def slotKey (q : Fin k→K) : ∀ i,PathSlots size q i→Unit ⊕ (Σ h,Role (size h))
  | .state,_ => Sum.inl ()
  | .interior,⟨i,j⟩ => Sum.inr ⟨q i,Sum.inr (Sum.inr j)⟩

def Shape (q q' : Fin k→K) (s : Patterns (PairSlots size q q')) (t : ℕ) : Prop :=
  ∀ i,∀ x : PathSlots size q i,∀ y : PathSlots size q' i,
    (s i).r (Sum.inl x) (Sum.inr y) ↔
      slotIndex size q i x=slotIndex size q' i y ∧
      (slotIndex size q i x).val<t ∧ slotKey size q i x=slotKey size q' i y

variable (T : ∀ h,Template (size h)) (hc : CanonicalTypes size T)
    (q q' : Fin k→K) {N A : ℕ} (f : Labellings size q N A 1) (g : Labellings size q' N A 1)

include hc
theorem leading_prefix_roles (i j : Fin k)
    (_hv : (actualBlock size T q f i).vertices=(actualBlock size T q' g j).vertices)
    (ht : (actualBlock size T q f i).tests=(actualBlock size T q' g j).tests)
    (h0 : actualState size q f i.castSucc=actualState size q' g j.castSucc)
    (h1 : actualState size q f i.succ=actualState size q' g j.succ) :
    ∃ he : q i=q' j,∀ z,blockMap size q f i z=
      blockMap size q' g j (cast (congrArg (fun h => Role (size h)) he) z) := by
  apply hc (q i) (q' j) (blockMap size q f i) (blockMap size q' g j)
  · intro b; rfl
  · intro z
    fin_cases z
    · exact h0
    · exact h1
  · apply Finset.coe_injective
    exact (mappedBlock_tests size T q f i).symm.trans (ht.trans (mappedBlock_tests size T q' g j))

/-- Equality of actual interior labels in a zero-deficit pair is
    precisely equality of their prefix block and their canonical local
    role. This lifts the geometric block equality to the full slot
    equality pattern without an automorphism factor. -/
theorem interior_label_iff (t : ℕ)
    (hstate : ∀ i j : Fin (k+1), actualState size q f i = actualState size q' g j ↔
      i.val=j.val ∧ i.val≤t)
    (hmatch : ∀ i j : Fin k,
      ((actualBlock size T q f i).vertices = (actualBlock size T q' g j).vertices ∧
       (actualBlock size T q f i).tests = (actualBlock size T q' g j).tests) ↔ i.val=j.val ∧ i.val<t)
    (hdis : ∀ i j : Fin k, ¬(i.val=j.val ∧ i.val<t) →
      Disjoint (actualBlock size T q f i).interior (actualBlock size T q' g j).interior)
    (i j : Fin k)
    (x : Fin (size (q i)))
    (y : Fin (size (q' j))) :
    (blockMap size q f i (Sum.inr (Sum.inr x)) = blockMap size q' g j (Sum.inr (Sum.inr y))) ↔
       i=j ∧ i.val<t ∧ (⟨q i,Sum.inr (Sum.inr x)⟩ : Σ h, Role (size h)) =
          ⟨q' j,Sum.inr (Sum.inr y)⟩ := by
  have hrole (h : i.val=j.val ∧ i.val<t) :
      ∃ he : q i=q' j, ∀ z, blockMap size q f i z =
        blockMap size q' g j (cast (congrArg (fun h => Role (size h)) he) z) := by
    obtain ⟨hv,hg⟩ := (hmatch i j).mpr h
    apply leading_prefix_roles size T hc q q' f g i j hv hg
    · exact (hstate i.castSucc j.castSucc).mpr ⟨h.1,(Nat.le_of_lt h.2)⟩
    · exact (hstate i.succ j.succ).mpr ⟨by change i.val+1=j.val+1; omega,by change i.val+1≤t; omega⟩
  constructor
  · intro h
    have hp : i.val=j.val ∧ i.val<t := by
      by_contra hn
      have hx : blockMap size q f i (Sum.inr (Sum.inr x)) ∈ (actualBlock size T q f i).interior := by
        change _ ∈ blockMap size q f i '' (T (q i)).block.interior
        rw [(T (q i)).interior_eq]
        exact ⟨_,⟨x,rfl⟩,rfl⟩
      have hy : blockMap size q' g j (Sum.inr (Sum.inr y)) ∈ (actualBlock size T q' g j).interior := by
        change _ ∈ blockMap size q' g j '' (T (q' j)).block.interior
        rw [(T (q' j)).interior_eq]
        exact ⟨_,⟨y,rfl⟩,rfl⟩
      exact Set.disjoint_left.mp (hdis i j hn) hx (h.symm ▸ hy)
    obtain ⟨he,hh⟩ := hrole hp
    have hxy : cast (congrArg (fun h => Role (size h)) he) (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr y) :=
      (blockMap size q' g j).injective ((hh (Sum.inr (Sum.inr x))).symm.trans h)
    refine ⟨Fin.ext hp.1,hp.2,Sigma.ext he ?_⟩
    exact (cast_heq _ _).symm.trans (heq_of_eq hxy)
  · rintro ⟨rfl,ht,hkey⟩
    obtain ⟨he,hh⟩ := hrole ⟨rfl,ht⟩
    have hx : HEq (Sum.inr (Sum.inr x) : Role (size (q i))) (Sum.inr (Sum.inr y) : Role (size (q' i))) :=
      (Sigma.mk.inj_iff.mp hkey).2
    have hxy : cast (congrArg (fun h => Role (size h)) he) (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr y) :=
      eq_of_heq ((cast_heq _ _).trans hx)
    rw [hh,hxy]


/-- Every actual zero-deficit equality pattern has the unique canonical
    prefix identification relation, as a relation on every typed slot. -/
theorem actual_shape (t : ℕ) (s : Patterns (PairSlots size q q'))
    (hs : kernel _ _ (pairRaw size q q' f g) = s)
    (hstate : ∀ i j : Fin (k+1), actualState size q f i = actualState size q' g j ↔
      i.val=j.val ∧ i.val≤t)
    (hmatch : ∀ i j : Fin k,
      ((actualBlock size T q f i).vertices = (actualBlock size T q' g j).vertices ∧
       (actualBlock size T q f i).tests = (actualBlock size T q' g j).tests) ↔ i.val=j.val ∧ i.val<t)
    (hdis : ∀ i j : Fin k, ¬(i.val=j.val ∧ i.val<t) →
      Disjoint (actualBlock size T q f i).interior (actualBlock size T q' g j).interior) :
    Shape size q q' s t ∧ (∀ i : Fin k, i.val<t → q i=q' i) := by
  constructor
  · rw [← hs]
    intro field x y
    cases field with
    | state =>
      change f.1 x = g.1 y ↔ x=y ∧ x.val<t ∧ (Sum.inl () : Unit ⊕ (Σ h, Role (size h))) = Sum.inl ()
      have he : f.1 x = g.1 y ↔ x.val=y.val ∧ x.val+1≤t := by
        have hh := hstate x.succ y.succ
        change (Sum.inr (Sum.inl (Sum.inr (f.1 x))) : Pool N A) = Sum.inr (Sum.inl (Sum.inr (g.1 y))) ↔
          x.val+1=y.val+1 ∧ x.val+1≤t at hh
        rw [Sum.inr.injEq,Sum.inl.injEq,Sum.inr.injEq] at hh
        omega
      rw [he]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨Fin.ext h1,by omega,rfl⟩
      · rintro ⟨rfl,h2,_⟩
        exact ⟨rfl,by omega⟩
    | interior =>
      obtain ⟨i,x⟩ := x
      obtain ⟨j,y⟩ := y
      change f.2 (slotEquiv size q ⟨i,x⟩)=g.2 (slotEquiv size q' ⟨j,y⟩) ↔
        i=j ∧ i.val<t ∧ (Sum.inr ⟨q i,Sum.inr (Sum.inr x)⟩ : Unit ⊕ (Σ h,Role (size h))) =
          Sum.inr ⟨q' j,Sum.inr (Sum.inr y)⟩
      have hh := interior_label_iff size T hc q q' f g t hstate hmatch hdis i j x y
      change (Sum.inr (Sum.inr (f.2 (slotEquiv size q ⟨i,x⟩))) : Pool N A)=
        Sum.inr (Sum.inr (g.2 (slotEquiv size q' ⟨j,y⟩))) ↔ _ at hh
      rw [Sum.inr.injEq,Sum.inr.injEq] at hh
      rw [Sum.inr.injEq]
      exact hh
  · intro i hi
    obtain ⟨hv,hg⟩ := (hmatch i i).mpr ⟨rfl,hi⟩
    obtain ⟨he,_⟩ := leading_prefix_roles size T hc q q' f g i i hv hg
      ((hstate i.castSucc i.castSucc).mpr ⟨rfl,hi.le⟩)
      ((hstate i.succ i.succ).mpr ⟨rfl,by change i.val+1≤t; omega⟩)
    exact he

/-- Every admissible zero-deficit abstract equality pattern has a
    canonical prefix shape, independent of how large the label pools are. -/
theorem leading_shape (s : Patterns (PairSlots size q q'))
    (hs : admissible size q q' s)
    (he : mass size q q' s =
      testNum size q q' T s) :
    ∃ t ≤ k, Shape size q q' s t ∧ ∀ i : Fin k, i.val<t → q i=q' i := by
  obtain ⟨N,A,f,g,h,t,ht,hstate,hmatch,hdis⟩ := realized_leading_pair size q q' T s hs he
  exact ⟨t,ht,actual_shape size T hc q q' f g t s h hstate hmatch hdis⟩

omit hc in
/-- For fixed prefix and type arrays, the admissible shape determines
    the entire equality pattern, not merely its class count. -/
theorem shape_unique (s s' : Patterns (PairSlots size q q')) (t : ℕ)
    (hs : admissible size q q' s) (hs' : admissible size q q' s')
    (h : Shape size q q' s t) (h' : Shape size q q' s' t) : s=s' := by
  funext i
  apply Setoid.ext
  rintro (x|x) (y|y)
  · exact ⟨fun hr => (hs i).1 x y hr ▸ (s' i).iseqv.refl _,fun hr => (hs' i).1 x y hr ▸ (s i).iseqv.refl _⟩
  · exact (h i x y).trans (h' i x y).symm
  · exact ⟨fun hr => (s' i).iseqv.symm ((h i y x).trans (h' i y x).symm |>.mp ((s i).iseqv.symm hr)),
      fun hr => (s i).iseqv.symm ((h' i y x).trans (h i y x).symm |>.mp ((s' i).iseqv.symm hr))⟩
  · exact ⟨fun hr => (hs i).2 x y hr ▸ (s' i).iseqv.refl _,fun hr => (hs' i).2 x y hr ▸ (s i).iseqv.refl _⟩


section Count

omit hc in theorem cast_role (A : K → Type) (inj : ∀ h, A h → Role (size h))
    {u v : K} (he : u=v) (y : A v) :
    cast (congrArg (fun h => Role (size h)) he) (inj u (cast (congrArg A he.symm) y)) = inj v y := by
  cases he
  rfl


omit hc in
/-- Every right-prefix slot has a matching left slot, because the two
    type arrays agree on the shared prefix. -/
theorem prefix_has_match (s : Patterns (PairSlots size q q')) (t : ℕ)
    (hsh : Shape size q q' s t) (hp : ∀ i : Fin k, i.val<t → q i=q' i)
    (field : Field) (y : PathSlots size q' field) (hy : (slotIndex size q' field y).val<t) :
    ∃ x : PathSlots size q field, (s field).r (Sum.inl x) (Sum.inr y) := by
  cases field with
  | state =>
    exact ⟨y,(hsh .state y y).mpr ⟨rfl,hy,rfl⟩⟩
  | interior =>
    obtain ⟨i,y⟩ := y
    have he := hp i hy
    let x : Fin (size (q i)) := cast (congrArg (fun h => Fin (size h)) he.symm) y
    refine ⟨⟨i,x⟩,(hsh .interior ⟨i,x⟩ ⟨i,y⟩).mpr ⟨rfl,hy,?_⟩⟩
    change (Sum.inr (⟨q i,Sum.inr (Sum.inr x)⟩ : Σ h, Role (size h)) : Unit ⊕ _) =
      Sum.inr ⟨q' i,Sum.inr (Sum.inr y)⟩
    apply congrArg Sum.inr
    apply Sigma.ext he
    exact (cast_heq _ _).symm.trans (by
      have hh : cast (congrArg (fun h => Role (size h)) he) (Sum.inr (Sum.inr x)) =
          (Sum.inr (Sum.inr y) : Role (size (q' i))) := by
        exact cast_role size (fun h => Fin (size h)) (fun _ j => Sum.inr (Sum.inr j)) he y
      exact heq_of_eq hh)
omit hc in
/-- Canonical representatives of pattern classes: every left slot
    and every right slot after the common prefix, with no repeats. -/
def classRepEquiv (s : Patterns (PairSlots size q q')) (t : ℕ)
    (hs : admissible size q q' s) (hsh : Shape size q q' s t)
    (hp : ∀ i : Fin k, i.val<t → q i=q' i) (field : Field) :
    (PathSlots size q field ⊕ {y : PathSlots size q' field // t≤(slotIndex size q' field y).val}) ≃
      Quotient (s field) := by
  let f : (PathSlots size q field ⊕ {y : PathSlots size q' field // t≤(slotIndex size q' field y).val}) →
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
        by_cases h : (slotIndex size q' field y).val<t
        · obtain ⟨x,hx⟩ := prefix_has_match size q q' s t hsh hp field y h
          exact ⟨Sum.inl x,Quotient.sound hx⟩
        · exact ⟨Sum.inr ⟨y,by omega⟩,rfl⟩

omit hc in
theorem class_card (s : Patterns (PairSlots size q q')) (t : ℕ)
    (hs : admissible size q q' s) (hsh : Shape size q q' s t)
    (hp : ∀ i : Fin k, i.val<t → q i=q' i) (field : Field) :
    Fintype.card (Quotient (s field)) =
      Fintype.card (PathSlots size q field) +
        Fintype.card {y : PathSlots size q' field // t≤(slotIndex size q' field y).val} := by
  classical
  rw [← Fintype.card_congr (classRepEquiv size q q' s t hs hsh hp field),Fintype.card_sum]

end Count

end RandomThresholds.LMLeadingPatternShape
