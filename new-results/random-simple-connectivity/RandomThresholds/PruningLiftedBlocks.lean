import RandomThresholds.PruningUniversalWordCover
import RandomThresholds.PruningIncidenceLabels

/-! Lifted vertex-space components are exactly genuine cosets, when
voltages are the inclusion of their actual rooted fundamental groups.
No identification of distinct components by their base label is used. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace RandomThresholds.Pruning

open SimpleGraph Monoid.CoprodI TriComplex

universe u v
variable {I : Type u} {J : Type v} [DecidableEq I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))

abbrev blockGroup (i : I) := (X i).WordClass (a i) (a i)

noncomputable instance blockGroup_decEq (i : I) : DecidableEq (blockGroup V E F X a i) := Classical.decEq _

abbrev BlockFreeProduct := Monoid.CoprodI (graphFactors (J := J) (blockGroup V E F X a))

def blockEmbed (i : I) : blockGroup V E F X a i →* BlockFreeProduct (J := J) V E F X a :=
  of (M := graphFactors (J := J) (blockGroup V E F X a)) (i := .inl i)

def blockVoltage (i : I) (e : E i) : BlockFreeProduct (J := J) V E F X a :=
  blockEmbed (J := J) V E F X a i ((p i).edgeGenerator e)

theorem blockVoltage_value (i : I) (w : List (Dart (E i))) :
    wordValue (blockVoltage (J := J) V E F X a p i) w =
      blockEmbed (J := J) V E F X a i
      (wordValue (p i).edgeGenerator w) := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [wordValue_cons,wordValue_cons,map_mul,ih]
    rcases d with ⟨k,b⟩
    cases b <;> simp [dartValue,blockVoltage]

theorem blockVoltage_face (i : I) (f : F i) :
    wordValue (blockVoltage (J := J) V E F X a p i) ((X i).faceWord f) = 1 := by
  rw [blockVoltage_value,(p i).edgeGenerator_face,map_one]

def blockCover (i : I) := (X i).voltageCover
  (blockVoltage (J := J) V E F X a p i) (blockVoltage_face V E F X a p i)

noncomputable def inverseWord (g : BlockFreeProduct (J := J) V E F X a) :
    GraphWord (J := J) (blockGroup V E F X a) :=
  (Word.equiv (M := graphFactors (J := J) (blockGroup V E F X a))) g⁻¹

theorem inverseWord_prod (g : BlockFreeProduct (J := J) V E F X a) :
    (inverseWord V E F X a g).prod = g⁻¹ :=
  (Word.equiv (M := graphFactors (J := J) (blockGroup V E F X a))).symm_apply_apply _

noncomputable def blockComponent (i : I) (g : BlockFreeProduct (J := J) V E F X a) :
    VertexCoset (J := J) (blockGroup V E F X a) :=
  vertexCosetOf _ (inverseWord V E F X a g) i

/-- The genuine internal voltage component equivalence. The inverse
coordinate accounts for right traversal versus left reduced-word tails. -/
theorem blockComponent_iff (i : I) (g h : BlockFreeProduct (J := J) V E F X a) :
    blockComponent V E F X a i g = blockComponent V E F X a i h ↔
      ∃ m : blockGroup V E F X a i,
        h = g * blockEmbed (J := J) V E F X a i m := by
  constructor
  · intro he
    have ht := congrArg (fun z : VertexCoset (J := J) (blockGroup V E F X a) => z.2.1) he
    change (Word.equivPair (.inl i) (inverseWord V E F X a g)).tail =
      (Word.equivPair (.inl i) (inverseWord V E F X a h)).tail at ht
    have hd := equal_tail_group_diff (graphFactors (J := J) (blockGroup V E F X a))
      (.inl i) (inverseWord V E F X a g) (inverseWord V E F X a h) ht
    rw [inverseWord_prod,inverseWord_prod,inv_inv] at hd
    refine ⟨(Word.equivPair (.inl i) (inverseWord V E F X a g)).head *
      (Word.equivPair (.inl i) (inverseWord V E F X a h)).head⁻¹,?_⟩
    change g⁻¹ * h = blockEmbed (J := J) V E F X a i _ at hd
    rw [← hd]
    group
  · rintro ⟨m,rfl⟩
    obtain ⟨w,hw,ht,_⟩ := same_tail_after_factor_mul
      (graphFactors (J := J) (blockGroup V E F X a)) (.inl i) m⁻¹
      (inverseWord V E F X a g)
    have he : w = inverseWord V E F X a (g * blockEmbed (J := J) V E F X a i m) := by
      apply (Word.equiv (M := graphFactors (J := J) (blockGroup V E F X a))).symm.injective
      change w.prod = (inverseWord V E F X a (g * blockEmbed (J := J) V E F X a i m)).prod
      change w.prod = blockEmbed (J := J) V E F X a i m⁻¹ * (inverseWord V E F X a g).prod at hw
      rw [inverseWord_prod,hw,inverseWord_prod,map_inv,mul_inv_rev]
    subst w
    change (⟨i,(Word.equivPair (.inl i) (inverseWord V E F X a g)).tail, _⟩ : VertexCoset _) =
      ⟨i,(Word.equivPair (.inl i) (inverseWord V E F X a (g * blockEmbed (J := J) V E F X a i m))).tail,_⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext ht.symm))

/-- All internally lifted paths stay in their actual component. -/
theorem block_walk_component (i : I) {g h : BlockFreeProduct (J := J) V E F X a}
    {x y : V i} {w : List (Dart (BlockFreeProduct (J := J) V E F X a × E i))}
    (hw : (blockCover (J := J) V E F X a p i).Walk (g,x) (h,y) w) :
    blockComponent V E F X a i g = blockComponent V E F X a i h := by
  have hu := (X i).cover_walk_eq_lift _ _ hw
  apply (blockComponent_iff V E F X a i g h).mpr
  rw [blockVoltage_value] at hu
  exact ⟨_,hu.2⟩

/-- Conversely each entire coset component is connected in the actual
internal lifted graph. -/
theorem block_component_walk (i : I) {g h : BlockFreeProduct (J := J) V E F X a}
    {x y : V i}
    (hc : blockComponent V E F X a i g = blockComponent V E F X a i h) :
    ∃ w, (blockCover (J := J) V E F X a p i).Walk (g,x) (h,y) w := by
  obtain ⟨m,hm⟩ := (blockComponent_iff V E F X a i g h).mp hc
  obtain ⟨w,hw,rfl⟩ : ∃ (w : List (Dart (E i))) (hw : (X i).Walk (a i) (a i) w),
      WordClass.mk hw = m := by
    induction m using Quotient.inductionOn with
    | _ m => exact ⟨m.1,m.2,rfl⟩
  have ht := (p i).wordValue_edgeGenerator hw
  rw [(p i).pathClass_base,WordClass.id_comp,WordClass.inv_id,WordClass.comp_id] at ht
  let v := reverseWord ((p i).path x).1 ++ w ++ ((p i).path y).1
  have hv : (X i).Walk x y v := ((Walk.reverse (X i) ((p i).path x).2).append hw).append ((p i).path y).2
  have hval : wordValue (blockVoltage (J := J) V E F X a p i) v =
      blockEmbed (J := J) V E F X a i (WordClass.mk hw) := by
    rw [blockVoltage_value]
    congr 1
    simp [v,wordValue_append,(p i).edgeGenerator_path,ht]
  have hh := (X i).liftWalk _ (blockVoltage_face (J := J) V E F X a p i) hv g
  rw [hval,← hm] at hh
  exact ⟨_,hh⟩

#print axioms blockComponent_iff
#print axioms block_walk_component
#print axioms block_component_walk

end RandomThresholds.Pruning
