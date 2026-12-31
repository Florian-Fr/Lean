import RandomThresholds.LMLeadingMomentBound

open Finset Set Function
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMSplitPatterns
open LMActualPairPatterns PatternMoments LMPairStats LMLeadingPatternShape
open LMWitnessForest LMActualPaths LMActualLeadingPairs LMWitnessCounting

variable {K : Type*} (size : K → ℕ) {k : ℕ} (q q' : Fin k → K)

abbrev SplitFixed := Bool ⊕ Bool

def sideMap (b : Bool) : Fixed → SplitFixed :=
  Sum.map id (fun _ => b)
def collapseFixed : SplitFixed → Fixed :=
  Sum.map id (fun _ => ())

def split (b : Bool) : PatternMoments.Slots (PairSlots size q q') Fixed →
    PatternMoments.Slots (PairSlots size q q') SplitFixed :=
  Sum.map (sideMap b) id

def collapse : PatternMoments.Slots (PairSlots size q q') SplitFixed →
    PatternMoments.Slots (PairSlots size q q') Fixed :=
  Sum.map collapseFixed id

theorem collapse_split (b : Bool) (z : PatternMoments.Slots (PairSlots size q q') Fixed) :
    collapse size q q' (split size q q' b z)=z := by
  rcases z with (b|u)|v <;> rfl

variable (T : ∀ h,Template (size h))
def splitSlotTests : Finset (Finset (PatternMoments.Slots (PairSlots size q q') SplitFixed)) :=
  ((Finset.univ : Finset (Fin k)).biUnion
    (fun i => (T (q i)).tests.image (Finset.image (split size q q' false ∘ leftBlockSlot size q q' i)))) ∪
    ((Finset.univ : Finset (Fin k)).biUnion
    (fun i => (T (q' i)).tests.image (Finset.image (split size q q' true ∘ rightBlockSlot size q q' i))))

theorem collapse_slotTests :
    (splitSlotTests size q q' T).image (Finset.image (collapse size q q')) =
      slotTests size q q' T := by
  unfold splitSlotTests slotTests
  rw [Finset.image_union,Finset.biUnion_image,Finset.biUnion_image]
  have hl (i : Fin k) : collapse size q q' ∘ (split size q q' false ∘ leftBlockSlot size q q' i) =
      leftBlockSlot size q q' i := funext fun _ => collapse_split _ _ _ _ _
  have hr (i : Fin k) : collapse size q q' ∘ (split size q q' true ∘ rightBlockSlot size q q' i) =
      rightBlockSlot size q q' i := funext fun _ => collapse_split _ _ _ _ _
  congr 1
  · apply Finset.biUnion_congr rfl
    intro i _
    rw [Finset.image_image,←image_map_comp,hl]
  · apply Finset.biUnion_congr rfl
    intro i _
    rw [Finset.image_image,←image_map_comp,hr]

variable (s : Patterns (PairSlots size q q'))

def classCollapse : ClassSlots (PairSlots size q q') SplitFixed s →
    ClassSlots (PairSlots size q q') Fixed s :=
  Sum.map collapseFixed id

theorem classCollapse_commutes (x : PatternMoments.Slots (PairSlots size q q') SplitFixed) :
    classCollapse size q q' s (classMap _ SplitFixed s x) =
      classMap _ Fixed s (collapse size q q' x) := by cases x <;> rfl

def splitClassTests : Finset (Finset (ClassSlots (PairSlots size q q') SplitFixed s)) :=
  (splitSlotTests size q q' T).image (Finset.image (classMap _ SplitFixed s))

def sameClassTests : Finset (Finset (ClassSlots (PairSlots size q q') Fixed s)) :=
  (slotTests size q q' T).image (Finset.image (classMap _ Fixed s))

theorem collapse_classTests :
    (splitClassTests size q q' T s).image (Finset.image (classCollapse size q q' s)) =
      sameClassTests size q q' T s := by
  unfold splitClassTests sameClassTests
  rw [←collapse_slotTests size q q' T,Finset.image_image,Finset.image_image,
    ←image_map_comp,←image_map_comp]
  have he : classCollapse size q q' s ∘ classMap _ SplitFixed s =
    classMap _ Fixed s ∘ collapse size q q' := funext (classCollapse_commutes size q q' s)
  rw [he]

def splitNum := (splitClassTests size q q' T s).card

theorem sameClassTests_card : (sameClassTests size q q' T s).card=testNum size q q' T s := by
  unfold sameClassTests testNum LMHyperPatterns.classTestCount
  congr 1
  ext e
  simp only [Finset.mem_image]
  constructor <;> rintro ⟨a,ha,h⟩ <;> refine ⟨a,ha,?_⟩ <;> rw [←h] <;> ext v <;> simp only [Finset.mem_image]

theorem splitNum_ge : testNum size q q' T s ≤ splitNum size q q' T s := by
  rw [←sameClassTests_card,←collapse_classTests]
  exact card_image_le

theorem splitNum_strict
    (a b : Finset (ClassSlots (PairSlots size q q') SplitFixed s))
    (ha : a∈splitClassTests size q q' T s) (hb : b∈splitClassTests size q q' T s)
    (hne : a≠b) (hc : a.image (classCollapse size q q' s)=b.image (classCollapse size q q' s)) :
    testNum size q q' T s<splitNum size q q' T s := by
  rw [←sameClassTests_card,←collapse_classTests]
  apply lt_of_le_of_ne card_image_le
  intro h
  exact hne (Finset.card_image_iff.mp h ha hb hc)


theorem split_test_distinct (i j : Fin k)
    (a : Finset (Role (size (q i)))) (b : Finset (Role (size (q' j))))
    (ha : a∈(T (q i)).tests) (hb : b∈(T (q' j)).tests)
    (hroot : Sum.inl (Sum.inr ())∈a.image (leftBlockSlot size q q' i))
    (heq : (a.image (leftBlockSlot size q q' i)).image (classMap _ Fixed s)=
      (b.image (rightBlockSlot size q q' j)).image (classMap _ Fixed s)) :
    testNum size q q' T s < splitNum size q q' T s := by
  let u := a.image (classMap _ SplitFixed s ∘ split size q q' false ∘ leftBlockSlot size q q' i)
  let v := b.image (classMap _ SplitFixed s ∘ split size q q' true ∘ rightBlockSlot size q q' j)
  have hu : u∈splitClassTests size q q' T s := by
    unfold splitClassTests splitSlotTests
    apply mem_image.mpr
    refine ⟨a.image (split size q q' false ∘ leftBlockSlot size q q' i),?_,?_⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨a,ha,rfl⟩⟩)
    · rw [Finset.image_image]
  have hv : v∈splitClassTests size q q' T s := by
    unfold splitClassTests splitSlotTests
    apply mem_image.mpr
    refine ⟨b.image (split size q q' true ∘ rightBlockSlot size q q' j),?_,?_⟩
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨b,hb,rfl⟩⟩)
    · rw [Finset.image_image]
  have hx : (Sum.inl (Sum.inr false) : ClassSlots (PairSlots size q q') SplitFixed s)∈u := by
    obtain ⟨z,hz,hz'⟩ := mem_image.mp hroot
    apply mem_image.mpr
    refine ⟨z,hz,?_⟩
    change classMap _ SplitFixed s (split size q q' false (leftBlockSlot size q q' i z))=_
    rw [hz']
    rfl
  have hy : (Sum.inl (Sum.inr false) : ClassSlots (PairSlots size q q') SplitFixed s)∉v := by
    intro hh
    obtain ⟨z,_,hz⟩ := mem_image.mp hh
    change classMap _ SplitFixed s (split size q q' true (rightBlockSlot size q q' j z))=_ at hz
    generalize rightBlockSlot size q q' j z = w at hz
    rcases w with (w|w)|w <;> simp [split,sideMap,classMap] at hz
  apply splitNum_strict size q q' T s u v hu hv (fun h => hy (h ▸ hx))
  have hl : classCollapse size q q' s ∘ (classMap _ SplitFixed s ∘ (split size q q' false ∘ leftBlockSlot size q q' i)) =
      classMap _ Fixed s ∘ leftBlockSlot size q q' i := by
    funext z
    change classCollapse size q q' s (classMap _ SplitFixed s (split size q q' false (leftBlockSlot size q q' i z)))=_
    rw [classCollapse_commutes,collapse_split]
    rfl
  have hr : classCollapse size q q' s ∘ (classMap _ SplitFixed s ∘ (split size q q' true ∘ rightBlockSlot size q q' j)) =
      classMap _ Fixed s ∘ rightBlockSlot size q q' j := by
    funext z
    change classCollapse size q q' s (classMap _ SplitFixed s (split size q q' true (rightBlockSlot size q q' j z)))=_
    rw [classCollapse_commutes,collapse_split]
    rfl
  dsimp only [u,v]
  rw [Finset.image_image,Finset.image_image,hl,hr]
  simpa only [Finset.image_image] using heq

theorem split_no_positive (hs : admissible size q q' s) :
    mass size q q' s ≤ splitNum size q q' T s :=
  (stats_no_positive size q q' T s hs).trans (splitNum_ge size q q' T s)


theorem positive_prefix_split_strict {N A : ℕ}
    (f : Labellings size q N A 1) (g : Labellings size q' N A 1)
    (hs : kernel _ _ (pairRaw size q q' f g)=s)
    (hk : 0<k)
    (hmatch : (mappedBlock size T q f ⟨0,hk⟩).tests=(mappedBlock size T q' g ⟨0,hk⟩).tests) :
    testNum size q q' T s < splitNum size q q' T s := by
  let i : Fin k := ⟨0,hk⟩
  let B := mappedBlock size T q f i
  obtain ⟨t,ht,ht'⟩ := B.fresh_pole_test
  have hr : fixedRoot N A∈B.roots := by
    rw [mappedBlock_roots]
    exact ⟨0,rfl⟩
  have hrt : fixedRoot N A∈t := by
    change fixedRoot N A∈(↑t:Set (Pool N A))
    rw [ht']
    exact Or.inr hr
  have ht2 : t∈(mappedBlock size T q' g i).tests := hmatch ▸ ht
  change t∈(mappedBlock size T q f i).tests at ht
  rw [mappedBlock_tests] at ht ht2
  obtain ⟨a,ha,hea⟩ := mem_image.mp ht
  obtain ⟨b,hb,heb⟩ := mem_image.mp ht2
  let E := classEmbedding (PairSlots size q q') (PoolType N A) Fixed s (pairRaw size q q' f g) hs
  have fac : (E : ClassSlots (PairSlots size q q') Fixed s → Labels (PoolType N A) Fixed) ∘ classMap _ Fixed s =
      labelMap _ _ Fixed (pairRaw size q q' f g) :=
    (funext (labelMap_factor _ _ Fixed s (pairRaw size q q' f g) hs)).symm
  let F := E.trans (poolEquiv N A).toEmbedding
  have hl : (F : ClassSlots (PairSlots size q q') Fixed s → Pool N A) ∘ classMap _ Fixed s ∘ leftBlockSlot size q q' i =
      blockMap size q f i := by
    funext z
    change poolEquiv N A (E (classMap _ Fixed s (leftBlockSlot size q q' i z)))=_
    rw [←Function.comp_apply (f:=E) (g:=classMap _ Fixed s),fac]
    exact leftBlockSlot_label size q q' f g i z
  have hr' : (F : ClassSlots (PairSlots size q q') Fixed s → Pool N A) ∘ classMap _ Fixed s ∘ rightBlockSlot size q q' i =
      blockMap size q' g i := by
    funext z
    change poolEquiv N A (E (classMap _ Fixed s (rightBlockSlot size q q' i z)))=_
    rw [←Function.comp_apply (f:=E) (g:=classMap _ Fixed s),fac]
    exact rightBlockSlot_label size q q' f g i z
  apply split_test_distinct size q q' T s i i a b ha hb
  · have hz : fixedRoot N A∈a.map (blockMap size q f i) := hea.symm ▸ hrt
    obtain ⟨z,hz,hz'⟩ := Finset.mem_map.mp hz
    refine mem_image.mpr ⟨z,hz,?_⟩
    have hh : poolEquiv N A (labelMap _ _ Fixed (pairRaw size q q' f g) (leftBlockSlot size q q' i z))=fixedRoot N A :=
      (leftBlockSlot_label size q q' f g i z).trans hz'
    generalize leftBlockSlot size q q' i z=w at hh ⊢
    have hh' : labelMap _ _ Fixed (pairRaw size q q' f g) w=Sum.inl (Sum.inr ()) := (poolEquiv N A).injective (show poolEquiv N A _=poolEquiv N A _ from hh)
    clear hh
    rcases w with (b|u)|⟨j,w⟩
    · simp [labelMap] at hh'
    · cases u; rfl
    · simp [labelMap] at hh'
  · apply Finset.image_injective F.injective
    rw [Finset.image_image,Finset.image_image,Finset.image_image,Finset.image_image,Function.comp_assoc,hl,Function.comp_assoc,hr']
    simpa [Finset.map_eq_image] using hea.trans heb.symm


/-- Distinguishing the roots forces every common-prefix collision to cost
an additional triangle; the only leading patterns have disjoint paths. -/
theorem split_leading_shape (hc : CanonicalTypes size T)
    (hs : admissible size q q' s) (he : mass size q q' s=splitNum size q q' T s) :
    Shape size q q' s 0 := by
  have h1 := stats_no_positive size q q' T s hs
  have h2 := splitNum_ge size q q' T s
  have hsame : mass size q q' s=testNum size q q' T s := by omega
  obtain ⟨N,A,f,g,hr,t,ht,hstate,hmatch,hdis⟩ := realized_leading_pair size q q' T s hs hsame
  have ht0 : t=0 := by
    by_contra hn
    let i : Fin k := ⟨0,by omega⟩
    have hmatch0 := (hmatch i i).mpr ⟨rfl,by dsimp [i]; omega⟩
    have hstrict := positive_prefix_split_strict size q q' T s f g hr (show 0<k by omega) hmatch0.2
    omega
  subst t
  exact (actual_shape size T hc q q' f g 0 s hr hstate hmatch hdis).1

end RandomThresholds.LMSplitPatterns
