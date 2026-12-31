import RandomThresholds.LeadingMomentBound

open Finset Set Function
open scoped BigOperators
noncomputable section

namespace RandomThresholds.SplitRootMoments
open ActualPairPatterns PatternMoments PairPatternStats LeadingPatternShape
  LeadingMomentBound ActualLeadingPairs WitnessForest WitnessTransport ActualWitnessPaths WitnessCounting CanonicalWitnessTypes

variable {K : Type*} (typ : K → DiskType) {k : ℕ} (q q' : Fin k → K)

noncomputable instance {R : Type*} : DecidableEq (Slots (PairSlots typ q q') R) := Classical.decEq _
noncomputable instance {R : Type*} (s : Patterns (PairSlots typ q q')) : DecidableEq (ClassSlots (PairSlots typ q q') R s) := Classical.decEq _

def splitLeft : Slots (PairSlots typ q q') Unit → Slots (PairSlots typ q q') Bool :=
  Sum.map (fun _ => false) id

def splitRight : Slots (PairSlots typ q q') Unit → Slots (PairSlots typ q q') Bool :=
  Sum.map (fun _ => true) id

def collapse : Slots (PairSlots typ q q') Bool → Slots (PairSlots typ q q') Unit :=
  Sum.map (fun _ => ()) id

theorem collapse_splitLeft (x : Slots (PairSlots typ q q') Unit) :
    collapse typ q q' (splitLeft typ q q' x) = x := by cases x <;> rfl

theorem collapse_splitRight (x : Slots (PairSlots typ q q') Unit) :
    collapse typ q q' (splitRight typ q q' x) = x := by cases x <;> rfl

/-- Two distinct fixed roots, while all freely assigned state slots
    come from their common remaining pool. -/
def splitSlotTests (T : ∀ h, Template (typ h)) :
    Finset (Sym2 (Slots (PairSlots typ q q') Bool)) := by
  classical
  exact ((Finset.univ : Finset (Fin k)).biUnion
    (fun i => (T (q i)).edges.image
      (Sym2.map (splitLeft typ q q' ∘ leftBlockSlot typ q q' i)))) ∪
    ((Finset.univ : Finset (Fin k)).biUnion
    (fun i => (T (q' i)).edges.image
      (Sym2.map (splitRight typ q q' ∘ rightBlockSlot typ q q' i))))

/-- Identifying the distinct roots makes exactly the same-root test
    family. This comparison works for every equality pattern. -/
theorem collapse_slotTests (T : ∀ h, Template (typ h)) :
    (splitSlotTests typ q q' T).image (Sym2.map (collapse typ q q')) =
      slotTests typ q q' T := by
  classical
  unfold splitSlotTests slotTests
  rw [Finset.image_union,Finset.biUnion_image,Finset.biUnion_image]
  have hl (i : Fin k) : collapse typ q q' ∘ (splitLeft typ q q' ∘ leftBlockSlot typ q q' i) =
      leftBlockSlot typ q q' i := funext fun _ => collapse_splitLeft _ _ _ _
  have hr (i : Fin k) : collapse typ q q' ∘ (splitRight typ q q' ∘ rightBlockSlot typ q q' i) =
      rightBlockSlot typ q q' i := funext fun _ => collapse_splitRight _ _ _ _
  simp_rw [Finset.image_image,← Sym2.map_comp,hl,hr]
  ext e
  simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_image]

def classCollapse (s : Patterns (PairSlots typ q q')) :
    ClassSlots (PairSlots typ q q') Bool s → ClassSlots (PairSlots typ q q') Unit s :=
  Sum.map (fun _ => ()) id

theorem classCollapse_commutes (s : Patterns (PairSlots typ q q'))
    (x : Slots (PairSlots typ q q') Bool) :
    classCollapse typ q q' s (classMap _ Bool s x) =
      classMap _ Unit s (collapse typ q q' x) := by cases x <;> rfl

def splitClassTests (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q')) :
    Finset (Sym2 (ClassSlots (PairSlots typ q q') Bool s)) := by
  classical
  exact (splitSlotTests typ q q' T).image (Sym2.map (classMap _ Bool s))

def sameClassTests (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q')) :
    Finset (Sym2 (ClassSlots (PairSlots typ q q') Unit s)) := by
  classical
  exact (slotTests typ q q' T).image (Sym2.map (classMap _ Unit s))

theorem collapse_classTests (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q')) :
    (splitClassTests typ q q' T s).image (Sym2.map (classCollapse typ q q' s)) =
      sameClassTests typ q q' T s := by
  classical
  unfold splitClassTests sameClassTests
  rw [← collapse_slotTests typ q q' T,Finset.image_image,Finset.image_image,
    ← Sym2.map_comp,← Sym2.map_comp]
  have he : classCollapse typ q q' s ∘ classMap _ Bool s =
    classMap _ Unit s ∘ collapse typ q q' := funext (classCollapse_commutes typ q q' s)
  rw [he]

def splitStats (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q')) :
    OverlapAsymptotics.Pattern :=
  let P := stats typ q q' T s
  { P with e := (splitClassTests typ q q' T s).card }

theorem splitStats_mass (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q')) :
    (splitStats typ q q' T s).mass = (stats typ q q' T s).mass := rfl

theorem sameClassTests_card_eq (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q')) :
    (sameClassTests typ q q' T s).card = (stats typ q q' T s).e := by
  unfold sameClassTests stats classTestCount
  congr 1
  ext e
  simp only [Finset.mem_image]

theorem splitStats_edges (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q')) :
    (stats typ q q' T s).e ≤ (splitStats typ q q' T s).e := by
  rw [← sameClassTests_card_eq typ q q' T s]
  change (sameClassTests typ q q' T s).card ≤ (splitClassTests typ q q' T s).card
  rw [← collapse_classTests typ q q' T]
  exact card_image_le

theorem splitStats_strict_of_collision (T : ∀ h, Template (typ h))
    (s : Patterns (PairSlots typ q q'))
    (e e' : Sym2 (ClassSlots (PairSlots typ q q') Bool s))
    (he : e ∈ splitClassTests typ q q' T s) (he' : e' ∈ splitClassTests typ q q' T s)
    (hne : e≠e')
    (hcollapse : Sym2.map (classCollapse typ q q' s) e = Sym2.map (classCollapse typ q q' s) e') :
    (stats typ q q' T s).e < (splitStats typ q q' T s).e := by
  rw [← sameClassTests_card_eq typ q q' T s]
  change (sameClassTests typ q q' T s).card < (splitClassTests typ q q' T s).card
  rw [← collapse_classTests typ q q' T]
  apply lt_of_le_of_ne card_image_le
  intro h
  have hinj := Finset.card_image_iff.mp h
  exact hne (hinj he he' hcollapse)


section Collision

variable {N A B D : ℕ} (f : Labellings typ q N A B D 1) (g : Labellings typ q' N A B D 1)
    (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q'))

/-- A labelled edge incident to the fixed root has one root slot and
    one free slot in its preimage. -/
theorem root_slot_preimage (e : Sym2 (Slots (PairSlots typ q q') Unit))
    (x : Σ i, PoolType N A B D i)
    (he : Sym2.map (labelMap _ _ Unit (pairRaw typ q q' f g)) e =
      s(Sum.inl (),Sum.inr x)) :
    ∃ y : Σ i, PairSlots typ q q' i, e=s(Sum.inl (),Sum.inr y) := by
  have hr : (Sum.inl () : Labels (PoolType N A B D) Unit) ∈
      Sym2.map (labelMap _ _ Unit (pairRaw typ q q' f g)) e := by rw [he]; simp
  have hx : (Sum.inr x : Labels (PoolType N A B D) Unit) ∈
      Sym2.map (labelMap _ _ Unit (pairRaw typ q q' f g)) e := by rw [he]; simp
  obtain ⟨u,hu,hue⟩ := Sym2.mem_map.mp hr
  obtain ⟨v,hv,hve⟩ := Sym2.mem_map.mp hx
  cases u with
  | inl u =>
    cases v with
    | inl v => contradiction
    | inr v =>
      refine ⟨v,?_⟩
      exact Sym2.eq_of_ne_mem Sum.inl_ne_inr hu hv (by simp) (by simp)
  | inr u => contradiction

/-- If a test edge at the fixed root is shared by the two paths, then
    splitting their distinguished roots creates at least one extra
    distinct quotient edge test. -/
theorem shared_root_test_strict (hs : kernel _ _ (pairRaw typ q q' f g) = s)
    (i j : Fin k) (ei : Sym2 (Role (typ (q i)))) (ej : Sym2 (Role (typ (q' j))))
    (hi : ei ∈ (T (q i)).edges) (hj : ej ∈ (T (q' j)).edges)
    (x : Σ h, PoolType N A B D h)
    (hei : Sym2.map (labelMap _ _ Unit (pairRaw typ q q' f g))
      (Sym2.map (leftBlockSlot typ q q' i) ei) = s(Sum.inl (),Sum.inr x))
    (hej : Sym2.map (labelMap _ _ Unit (pairRaw typ q q' f g))
      (Sym2.map (rightBlockSlot typ q q' j) ej) = s(Sum.inl (),Sum.inr x)) :
    (stats typ q q' T s).e < (splitStats typ q q' T s).e := by
  classical
  let e := Sym2.map (leftBlockSlot typ q q' i) ei
  let e' := Sym2.map (rightBlockSlot typ q q' j) ej
  let a := Sym2.map (classMap _ Bool s) (Sym2.map (splitLeft typ q q') e)
  let b := Sym2.map (classMap _ Bool s) (Sym2.map (splitRight typ q q') e')
  have ha : a ∈ splitClassTests typ q q' T s := by
    unfold splitClassTests
    apply mem_image.mpr
    refine ⟨_,?_,rfl⟩
    unfold splitSlotTests
    apply Finset.mem_union_left
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,?_⟩
    apply mem_image.mpr
    exact ⟨ei,hi,(Sym2.map_map ei).symm⟩
  have hb : b ∈ splitClassTests typ q q' T s := by
    unfold splitClassTests
    apply mem_image.mpr
    refine ⟨_,?_,rfl⟩
    unfold splitSlotTests
    apply Finset.mem_union_right
    apply mem_biUnion.mpr
    refine ⟨j,mem_univ _,?_⟩
    apply mem_image.mpr
    exact ⟨ej,hj,(Sym2.map_map ej).symm⟩
  obtain ⟨y,hy⟩ := root_slot_preimage typ q q' f g e x hei
  obtain ⟨z,hz⟩ := root_slot_preimage typ q q' f g e' x hej
  have hne : a≠b := by
    dsimp only [a,b]
    rw [hy,hz]
    simp only [Sym2.map_mk,splitLeft,splitRight,Sum.map_inl,Sum.map_inr,id_eq,
      classMap]
    simp
  have hcollapse : Sym2.map (classCollapse typ q q' s) a =
      Sym2.map (classCollapse typ q q' s) b := by
    have hl : classCollapse typ q q' s ∘ classMap _ Bool s ∘ splitLeft typ q q' =
        classMap _ Unit s := funext fun x => by
      change classCollapse typ q q' s (classMap _ Bool s (splitLeft typ q q' x)) = _
      rw [classCollapse_commutes,collapse_splitLeft]
    have hr : classCollapse typ q q' s ∘ classMap _ Bool s ∘ splitRight typ q q' =
        classMap _ Unit s := funext fun x => by
      change classCollapse typ q q' s (classMap _ Bool s (splitRight typ q q' x)) = _
      rw [classCollapse_commutes,collapse_splitRight]
    dsimp only [a,b]
    simp only [Sym2.map_map,hl,hr]
    let E := classEmbedding (PairSlots typ q q') (PoolType N A B D) Unit s
      (pairRaw typ q q' f g) hs
    apply Sym2.map.injective E.injective
    change Sym2.map E (Sym2.map (classMap _ Unit s) e) = Sym2.map E (Sym2.map (classMap _ Unit s) e')
    have hh : E ∘ classMap _ Unit s = labelMap _ _ Unit (pairRaw typ q q' f g) :=
      (funext (labelMap_factor _ _ Unit s (pairRaw typ q q' f g) hs)).symm
    simp only [Sym2.map_map,hh]
    exact hei.trans hej.symm
  exact splitStats_strict_of_collision typ q q' T s a b ha hb hne hcollapse


end Collision

section Strict

variable (T : ∀ h, BalancedTemplate (typ h)) (s : Patterns (PairSlots typ q q'))

/-- In a zero-deficit same-root pair with a nonempty common prefix,
    splitting the two distinguished roots strictly increases the test
    count: use a root neighbor in the shared first witness. -/
theorem positive_prefix_split_strict {N A B D : ℕ}
    (f : Labellings typ q N A B D 1) (g : Labellings typ q' N A B D 1)
    (hs : kernel _ _ (pairRaw typ q q' f g) = s) (t : ℕ) (ht : 0<t) (htk : t≤k)
    (hmatch : ∀ i j : Fin k,
      ((actualBlock typ T q f i).vertices = (actualBlock typ T q' g j).vertices ∧
       (actualBlock typ T q f i).graph = (actualBlock typ T q' g j).graph) ↔ i.val=j.val ∧ i.val<t) :
    (stats typ q q' (fun h => (T h).toTemplate) s).e <
      (splitStats typ q q' (fun h => (T h).toTemplate) s).e := by
  classical
  let i : Fin k := ⟨0,by omega⟩
  obtain ⟨hv,hg⟩ := (hmatch i i).mpr ⟨rfl,ht⟩
  have hroot : fixedRoot N A B D ∈ (actualBlock typ T q f i).roots := by
    rw [actualBlock_roots]
    exact Or.inl rfl
  obtain ⟨y,hy,hry⟩ := (actualBlock typ T q f i).root_neighbor _ hroot
  have hry' : (actualBlock typ T q' g i).graph.Adj (fixedRoot N A B D) y := hg ▸ hry
  have he : s(fixedRoot N A B D,y) ∈ (actualBlock typ T q f i).graph.edgeSet := hry
  have he' : s(fixedRoot N A B D,y) ∈ (actualBlock typ T q' g i).graph.edgeSet := hry'
  rw [actualBlock_edges] at he he'
  obtain ⟨ei,hei,heq⟩ := Finset.mem_image.mp (show s(fixedRoot N A B D,y) ∈
    blockTests typ (fun h => (T h).toTemplate) q f i from he)
  obtain ⟨ej,hej,heq'⟩ := Finset.mem_image.mp (show s(fixedRoot N A B D,y) ∈
    blockTests typ (fun h => (T h).toTemplate) q' g i from he')
  obtain ⟨x,hx⟩ : ∃ x : Σ h, PoolType N A B D h, (poolEquiv N A B D) (Sum.inr x) = y := by
    have hS : y ∉ poolStates N A B D := fun h => Set.disjoint_left.mp
      (actualBlock typ T q f i).interior_type hy h
    cases h : (poolEquiv N A B D).symm y with
    | inl u =>
      have he := congrArg (poolEquiv N A B D) h
      rw [Equiv.apply_symm_apply] at he
      exact False.elim (hS ⟨Sum.inl (),he.symm⟩)
    | inr x =>
      exact ⟨x,(congrArg (poolEquiv N A B D) h).symm.trans ((poolEquiv N A B D).apply_symm_apply y)⟩
  apply shared_root_test_strict typ q q' f g (fun h => (T h).toTemplate) s hs i i ei ej hei hej x
  · apply Sym2.map.injective (poolEquiv N A B D).injective
    simp only [Sym2.map_map,Sym2.map_mk]
    have hh : (poolEquiv N A B D : Labels (PoolType N A B D) Unit → Pool N A B D) ∘
        labelMap _ _ Unit (pairRaw typ q q' f g) ∘ leftBlockSlot typ q q' i =
          blockMap typ q f i := funext (leftBlockSlot_label typ q q' f g i)
    rw [hh,hx]
    exact heq
  · apply Sym2.map.injective (poolEquiv N A B D).injective
    simp only [Sym2.map_map,Sym2.map_mk]
    have hh : (poolEquiv N A B D : Labels (PoolType N A B D) Unit → Pool N A B D) ∘
        labelMap _ _ Unit (pairRaw typ q q' f g) ∘ rightBlockSlot typ q q' i =
          blockMap typ q' g i := funext (rightBlockSlot_label typ q q' f g i)
    rw [hh,hx]
    exact heq'

theorem split_no_positive (hs : admissible typ q q' s) :
    (splitStats typ q q' (fun h => (T h).toTemplate) s).mass ≤
      (splitStats typ q q' (fun h => (T h).toTemplate) s).e := by
  rw [splitStats_mass]
  exact (stats_no_positive typ q q' T s hs).trans (splitStats_edges typ q q' _ s)

/-- Every zero-deficit split-root pattern has disjoint path slots:
    it corresponds to common-prefix length zero after root identification. -/
theorem split_leading_shape (hc : CanonicalTypes typ T) (hs : admissible typ q q' s)
    (he : (splitStats typ q q' (fun h => (T h).toTemplate) s).mass =
      (splitStats typ q q' (fun h => (T h).toTemplate) s).e) :
    Shape typ q q' s 0 := by
  have hsame : (stats typ q q' (fun h => (T h).toTemplate) s).mass =
      (stats typ q q' (fun h => (T h).toTemplate) s).e := by
    have h1 := stats_no_positive typ q q' T s hs
    have h2 := splitStats_edges typ q q' (fun h => (T h).toTemplate) s
    rw [splitStats_mass] at he
    omega
  obtain ⟨N,A,B,D,f,g,hr,t,ht,hstate,hmatch,hdis⟩ :=
    realized_leading_pair typ q q' T s hs hsame
  have ht0 : t=0 := by
    by_contra hn
    have hstrict := positive_prefix_split_strict typ q q' T s f g hr t (by omega) ht hmatch
    rw [splitStats_mass] at he
    omega
  subst t
  exact (actual_shape typ T hc q q' f g 0 s hr hstate hmatch hdis).1

end Strict


section ActualSplit

variable {N A B D : ℕ} (f : Labellings typ q N A B D 1) (g : Labellings typ q' N A B D 1)
    (T : ∀ h, Template (typ h))

abbrev SplitPool (N A B D : ℕ) := Labels (PoolType N A B D) Bool

noncomputable instance (N A B D : ℕ) : DecidableEq (SplitPool N A B D) := Classical.decEq _
noncomputable instance (N A B D : ℕ) : Fintype (SplitPool N A B D) := by
  unfold SplitPool Labels
  infer_instance

/-- Relabel the old one-root model into a chosen root of the common
    two-root model; all free pool labels are shared. -/
def poolSide (N A B D : ℕ) (side : Bool) : Pool N A B D ↪ SplitPool N A B D :=
  (poolEquiv N A B D).symm.toEmbedding.trans
    ((⟨fun _ : Unit => side,by intro x y _; cases x; cases y; rfl⟩ : Unit ↪ Bool).sumMap
      (Function.Embedding.refl _))

def splitCandidateTests (side : Bool) (q : Fin k → K)
    (f : Labellings typ q N A B D 1) : Finset (Sym2 (SplitPool N A B D)) :=
  (candidateTests typ T q f).image (Sym2.map (poolSide N A B D side))

theorem splitLeft_label (x : Slots (PairSlots typ q q') Unit) :
    labelMap _ _ Bool (pairRaw typ q q' f g) (splitLeft typ q q' x) =
      poolSide N A B D false (poolEquiv N A B D (labelMap _ _ Unit (pairRaw typ q q' f g) x)) := by
  rcases x with _|⟨i,x⟩
  · rfl
  · cases i <;> rfl

theorem splitRight_label (x : Slots (PairSlots typ q q') Unit) :
    labelMap _ _ Bool (pairRaw typ q q' f g) (splitRight typ q q' x) =
      poolSide N A B D true (poolEquiv N A B D (labelMap _ _ Unit (pairRaw typ q q' f g) x)) := by
  rcases x with _|⟨i,x⟩
  · rfl
  · cases i <;> rfl

theorem splitSlotTests_image :
    (splitSlotTests typ q q' T).image (Sym2.map (labelMap _ _ Bool (pairRaw typ q q' f g))) =
      splitCandidateTests typ T false q f ∪ splitCandidateTests typ T true q' g := by
  classical
  unfold splitSlotTests splitCandidateTests candidateTests
  simp only [Finset.image_union,Finset.biUnion_image]
  have hl (i : Fin k) : labelMap _ _ Bool (pairRaw typ q q' f g) ∘
      (splitLeft typ q q' ∘ leftBlockSlot typ q q' i) =
        poolSide N A B D false ∘ blockMap typ q f i := funext fun x => by
    change labelMap _ _ Bool (pairRaw typ q q' f g) (splitLeft typ q q' (leftBlockSlot typ q q' i x)) = _
    rw [splitLeft_label,leftBlockSlot_label]
    rfl
  have hr (i : Fin k) : labelMap _ _ Bool (pairRaw typ q q' f g) ∘
      (splitRight typ q q' ∘ rightBlockSlot typ q q' i) =
        poolSide N A B D true ∘ blockMap typ q' g i := funext fun x => by
    change labelMap _ _ Bool (pairRaw typ q q' f g) (splitRight typ q q' (rightBlockSlot typ q q' i x)) = _
    rw [splitRight_label,rightBlockSlot_label]
    rfl
  simp_rw [Finset.image_image,← Sym2.map_comp,hl,hr]
  unfold blockTests
  simp_rw [Finset.image_image,← Sym2.map_comp]

theorem splitSlotTests_card :
    (splitCandidateTests typ T false q f ∪ splitCandidateTests typ T true q' g).card =
      labelTestCount _ _ Bool (splitSlotTests typ q q' T) (pairRaw typ q q' f g) := by
  classical
  rw [← splitSlotTests_image typ q q' f g T]
  unfold labelTestCount
  congr 1
  ext e
  simp only [Finset.mem_image]

/-- The genuine distinct-root two-path moment sum over candidates which
    avoid the other fixed root, grouped by every equality pattern. -/
theorem actual_split_pair_grouped (p : ℝ) :
    (∑ fg : Labellings typ q N A B D 1 × Labellings typ q' N A B D 1,
      p^((splitCandidateTests typ T false q fg.1) ∪ (splitCandidateTests typ T true q' fg.2)).card) =
      ∑ s : Patterns (PairSlots typ q q'),
        if admissible typ q q' s then patternWeight _ (PoolType N A B D) Bool
          (splitSlotTests typ q q' T) s p else 0 := by
  classical
  rw [← grouped_test_weight _ _ Bool (splitSlotTests typ q q' T) p (admissible typ q q')]
  let e := pairRawEquiv typ q q' N A B D
  calc
    _ = ∑ h : {f : RawLabel (PairSlots typ q q') (PoolType N A B D) //
          admissible typ q q' (kernel _ _ f)},
        p^(labelTestCount _ _ Bool (splitSlotTests typ q q' T) h.val) := by
      apply Fintype.sum_equiv e
      intro fg
      exact congrArg (fun n => p^n) (splitSlotTests_card typ q q' fg.1 fg.2 T)
    _ = _ := by rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

end ActualSplit


section Limit

open Filter Topology

theorem split_weight_eq (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q'))
    (N A B D : ℕ) (p : ℝ) :
    patternWeight (PairSlots typ q q') (PoolType N A B D) Bool (splitSlotTests typ q q' T) s p =
      (splitStats typ q q' T s).expected N A B D 1 p := by
  unfold patternWeight OverlapAsymptotics.Pattern.expected splitStats stats splitClassTests classTestCount
  rw [OverlapAsymptotics.Pattern.labels_card,field_univ]
  simp [PoolType,mul_assoc]
  refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
  congr 2
  ext e
  simp only [Finset.mem_image]

variable [Fintype K] (T : ∀ h, BalancedTemplate (typ h))

def splitMomentSum (k N A B D : ℕ) (p : ℝ) : ℝ :=
  ∑ q : Fin k → K, ∑ q' : Fin k → K,
    ∑ fg : Labellings typ q N A B D 1 × Labellings typ q' N A B D 1,
      p^((splitCandidateTests typ (fun h => (T h).toTemplate) false q fg.1) ∪
        splitCandidateTests typ (fun h => (T h).toTemplate) true q' fg.2).card

def splitLeadingLimit (k : ℕ) (y : ℝ) : ℝ := by
  classical
  exact ∑ q : Fin k → K, ∑ q' : Fin k → K, ∑ s : Patterns (PairSlots typ q q'),
    let P := splitStats typ q q' (fun h => (T h).toTemplate) s
    if admissible typ q q' s ∧ P.mass=P.e then y^(P.s+P.a+P.b+P.d) else 0

/-- The exact distinct-root truncated path product moment sum has a
    finite limit over only the zero-deficit split-root patterns. -/
theorem splitMoment_tendsto (k : ℕ)
    (N A B D : ℕ → ℕ) (p : ℕ → ℝ) (y : ℝ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hD : Tendsto D atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n : ℝ)*p n) atTop (𝓝 y))
    (hAp : Tendsto (fun n => (A n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hBp : Tendsto (fun n => (B n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hDp : Tendsto (fun n => (D n : ℝ)*(p n)^3) atTop (𝓝 y)) :
    Tendsto (fun n => splitMomentSum typ T k (N n) (A n) (B n) (D n) (p n))
      atTop (𝓝 (splitLeadingLimit typ T k y)) := by
  classical
  unfold splitMomentSum splitLeadingLimit
  simp_rw [actual_split_pair_grouped]
  apply tendsto_finsetSum
  intro q _
  apply tendsto_finsetSum
  intro q' _
  apply tendsto_finsetSum
  intro s _
  let P := splitStats typ q q' (fun h => (T h).toTemplate) s
  simp_rw [split_weight_eq]
  change Tendsto (fun n => if admissible typ q q' s then
      P.expected (N n) (A n) (B n) (D n) 1 (p n) else 0) atTop
    (𝓝 (if admissible typ q q' s ∧ P.mass=P.e then y^(P.s+P.a+P.b+P.d) else 0))
  by_cases h : admissible typ q q' s
  · have hle := split_no_positive typ q q' T s h
    simp_rw [ite_eq_left h]
    by_cases he : P.mass=P.e
    · rw [ite_eq_left (show admissible typ q q' s ∧ P.mass=P.e from ⟨h,he⟩)]
      have hh := OverlapAsymptotics.Pattern.expected_tendsto N A B D p y 1
        hN hA hB hD hp hNp hAp hBp hDp P hle
      simpa [he] using hh
    · rw [ite_eq_right (show ¬(admissible typ q q' s ∧ P.mass=P.e) from fun h' => he h'.2)]
      exact OverlapAsymptotics.Pattern.expected_tendsto_zero N A B D p y 1
        hN hA hB hD hp hNp hAp hBp hDp P (lt_of_le_of_ne hle he)
  · simp_rw [ite_eq_right h,ite_eq_right (show ¬(admissible typ q q' s ∧ P.mass=P.e) from fun h' => h h'.1)]
    exact tendsto_const_nhds

omit [Fintype K] in
/-- With prefix length zero, the class count is the sum of the free
    slot counts of the two independent type arrays. -/
theorem split_class_exponent (q q' : Fin k → K)
    (s : Patterns (PairSlots typ q q'))
    (hs : admissible typ q q' s) (hsh : Shape typ q q' s 0) :
    let P := splitStats typ q q' (fun h => (T h).toTemplate) s
    P.s+P.a+P.b+P.d =
      (k+countA typ q+countB typ q+countD typ q) +
      (k+countA typ q'+countB typ q'+countD typ q') := by
  classical
  have h (field : Field) : Fintype.card (Quotient (s field)) =
      Fintype.card (PathSlots typ q field) + Fintype.card (PathSlots typ q' field) := by
    rw [class_card typ q q' s 0 hs hsh (fun i hi => False.elim (Nat.not_lt_zero _ hi))]
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun y : PathSlots typ q' field => Nat.zero_le (slotIndex typ q' field y).val))]
  dsimp [splitStats,stats]
  rw [h .state,h .a,h .b,h .d]
  rw [pathSlots_card typ q .a,pathSlots_card typ q' .a,
    pathSlots_card typ q .b,pathSlots_card typ q' .b,pathSlots_card typ q .d,pathSlots_card typ q' .d]
  simp [roleCount,countA,countB,countD]
  omega

/-- At most one split-root zero-deficit pattern contributes for fixed
    type arrays, and its role count is the independent total. -/
theorem splitLeadingLimit_le (hc : CanonicalTypes typ T) (k : ℕ) (y : ℝ) (hy : 0≤y) :
    splitLeadingLimit typ T k y ≤ (lambda typ y)^(2*k) := by
  classical
  unfold splitLeadingLimit
  let w (q : Fin k → K) := y^(k+countA typ q+countB typ q+countD typ q)
  have h (q q' : Fin k → K) :
      (∑ s : Patterns (PairSlots typ q q'),
        let P := splitStats typ q q' (fun h => (T h).toTemplate) s
        if admissible typ q q' s ∧ P.mass=P.e then y^(P.s+P.a+P.b+P.d) else 0) ≤
          w q*w q' := by
    let good (s : Patterns (PairSlots typ q q')) :=
      admissible typ q q' s ∧
        (splitStats typ q q' (fun h => (T h).toTemplate) s).mass =
        (splitStats typ q q' (fun h => (T h).toTemplate) s).e
    let U := (Finset.univ : Finset (Patterns (PairSlots typ q q'))).filter good
    have hU : U.card≤1 := by
      apply Finset.card_le_one.mpr
      intro s hs z hz
      have h1 : good s := (Finset.mem_filter.mp hs).2
      have h2 : good z := (Finset.mem_filter.mp hz).2
      exact shape_unique typ q q' s z 0 h1.1 h2.1
        (split_leading_shape typ q q' T s hc h1.1 h1.2)
        (split_leading_shape typ q q' T z hc h2.1 h2.2)
    change (∑ s, if good s then _ else 0) ≤ _
    rw [← Finset.sum_filter]
    calc
      _ = ∑ _s ∈ U, w q*w q' := by
        apply sum_congr rfl
        intro s hs
        have hg : good s := (Finset.mem_filter.mp hs).2
        rw [split_class_exponent typ T q q' s hg.1 (split_leading_shape typ q q' T s hc hg.1 hg.2),
          pow_add]
      _ = (U.card : ℝ)*(w q*w q') := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_of_le_one_left
        · exact mul_nonneg (pow_nonneg hy _) (pow_nonneg hy _)
        · exact_mod_cast hU
  calc
    _ ≤ ∑ q : Fin k → K, ∑ q' : Fin k → K, w q*w q' :=
      sum_le_sum fun q _ => sum_le_sum fun q' _ => h q q'
    _ = (∑ q : Fin k → K, w q)^2 := by rw [pow_two,sum_mul]; simp_rw [mul_sum]
    _ = _ := by
      unfold w
      rw [leading_type_sum,← pow_mul,Nat.mul_comm]

end Limit

end RandomThresholds.SplitRootMoments
