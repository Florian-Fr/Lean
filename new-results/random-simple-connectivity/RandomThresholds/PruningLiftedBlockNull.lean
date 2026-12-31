import RandomThresholds.PruningLiftedBlocks

/-! The coset components of actual vertex-space covers are simply
connected in the edge-word model; exact block cover equivalence. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [DecidableEq I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))

theorem blockEmbed_inj (i : I) :
    Function.Injective (blockEmbed (J := J) V E F X a i) :=
  of_injective (M := graphFactors (J := J) (blockGroup V E F X a)) (.inl i)

/-- Every component of the actual block cover is a universal word cover. -/
theorem block_cover_null (i : I) {b : BlockFreeProduct (J := J) V E F X a × V i}
    {w : List (Dart (BlockFreeProduct (J := J) V E F X a × E i))}
    (hw : (blockCover (J := J) V E F X a p i).Walk b b w) :
    (blockCover (J := J) V E F X a p i).PathRel b b w [] := by
  let φ := blockVoltage (J := J) V E F X a p i
  let v := w.map projectCoverDart
  have hv : (X i).Walk b.2 b.2 v :=
    (X i).project_cover_walk φ (blockVoltage_face V E F X a p i) hw
  have he := (X i).cover_walk_eq_lift φ (blockVoltage_face V E F X a p i) hw
  have hg : wordValue φ v = 1 := mul_left_cancel (he.2.symm.trans (mul_one b.1).symm)
  change wordValue (blockVoltage V E F X a p i) v = 1 at hg
  rw [blockVoltage_value] at hg
  have hi : wordValue (p i).edgeGenerator v = 1 :=
    blockEmbed_inj (J := J) V E F X a i (hg.trans (map_one _).symm)
  rw [(p i).wordValue_edgeGenerator hv] at hi
  have hj : WordClass.mk hv = WordClass.id b.2 := by
    have h := congrArg (fun q : (X i).WordClass (a i) (a i) =>
      ((p i).pathClass b.2).inv.comp (q.comp ((p i).pathClass b.2))) hi
    change ((p i).pathClass b.2).inv.comp
      (((((p i).pathClass b.2).comp (WordClass.mk hv)).comp ((p i).pathClass b.2).inv).comp
        ((p i).pathClass b.2)) =
      ((p i).pathClass b.2).inv.comp ((WordClass.id _).comp ((p i).pathClass b.2)) at h
    simp only [WordClass.comp_assoc,WordClass.inv_comp,WordClass.comp_id,WordClass.id_comp] at h
    rw [← WordClass.comp_assoc ((p i).pathClass b.2).inv, WordClass.inv_comp,
      WordClass.id_comp] at h
    exact h
  have hr : (X i).PathRel b.2 b.2 v [] := WordClass.eq_of_mk hv (.nil _) hj
  have hl := (X i).lift_pathRel φ (blockVoltage_face V E F X a p i) hr b.1
  rw [← he.1,← he.2] at hl
  exact hl

#print axioms blockEmbed_inj
#print axioms block_cover_null

end RandomThresholds.Pruning
