import RandomThresholds.PruningPhaseMetric

/-! Simultaneous freezing of small closed edge-dual components: their
actual face labels are disjoint from old frozen labels and have no
cross-component face adjacency. The combined frozen size bound and
exact newly frozen active mass follow automatically. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F I : Type} [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) {S : FaceState X.incident}
variable (P : FrozenFaces X S) (M : ℕ)

structure FreezeGroups where
  groups : Finset I
  faces : I → Finset F
  active : ∀ i ∈ groups, faces i ⊆ S.faces \ P.faces
  disjoint : (groups : Set I).PairwiseDisjoint faces
  closed : ∀ i ∈ groups, ∀ f ∈ faces i, ∀ e, X.incident e f →
    ∃ g ∈ faces i, g ≠ f ∧ X.incident e g
  small : ∀ i ∈ groups, (faces i).card ≤ M
  whole : ∀ i ∈ groups, ∀ f ∈ faces i, ∀ g ∈ S.faces, X.FaceAdj f g → g ∈ faces i
  noOldAdj : ∀ i ∈ groups, ∀ f ∈ faces i, ∀ g ∈ P.faces, ¬ X.FaceAdj f g
  noCrossAdj : ∀ i ∈ groups, ∀ j ∈ groups, i ≠ j →
    ∀ f ∈ faces i, ∀ g ∈ faces j, ¬ X.FaceAdj f g

variable {X P M} (G : FreezeGroups (I := I) X P M)

def FreezeGroups.added : Finset F := G.groups.biUnion G.faces

theorem FreezeGroups.old_disjoint :
    Disjoint P.faces G.added := by
  apply Finset.disjoint_left.mpr
  intro f hf hg
  obtain ⟨i,hi,hif⟩ := Finset.mem_biUnion.mp hg
  exact (Finset.mem_sdiff.mp (G.active i hi hif)).2 hf

def FreezeGroups.frozen : FrozenFaces X S where
  faces := P.faces ∪ G.added
  sub f hf := by
    rcases Finset.mem_union.mp hf with h|h
    · exact P.sub h
    · obtain ⟨i,hi,hif⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_sdiff.mp (G.active i hi hif)).1
  closed := by
    intro f hf e he
    rcases Finset.mem_union.mp hf with h|h
    · obtain ⟨g,hg,hne,hinc⟩ := P.closed f h e he
      exact ⟨g,Finset.mem_union_left _ hg,hne,hinc⟩
    · obtain ⟨i,hi,hif⟩ := Finset.mem_biUnion.mp h
      obtain ⟨g,hg,hne,hinc⟩ := G.closed i hi f hif e he
      exact ⟨g,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hg⟩),hne,hinc⟩

theorem FreezeGroups.sub : P.faces ⊆ G.frozen.faces := Finset.subset_union_left

theorem FreezeGroups.gain :
    G.frozen.faces.card - P.faces.card = ∑ i ∈ G.groups, (G.faces i).card := by
  classical
  have h := Finset.card_union_of_disjoint G.old_disjoint
  change (P.faces ∪ G.added).card = _ at h
  change (P.faces ∪ G.added).card - P.faces.card = _
  rw [h,show G.added.card = ∑ i ∈ G.groups, (G.faces i).card from Finset.card_biUnion G.disjoint]
  omega

theorem FaceAdj.symm (f g : F) (h : X.FaceAdj f g) : X.FaceAdj g f :=
  ⟨h.choose,h.choose_spec.2,h.choose_spec.1⟩

/-- Membership in the old frozen set or a chosen new group is constant
along every dual-face chain inside the combined frozen set. -/
theorem FreezeGroups.old_stable {Q : Finset F} (hQ : Q ⊆ G.frozen.faces)
    {f g : {f : F // f ∈ Q}}
    (h : Relation.EqvGen (fun f g : {f : F // f ∈ Q} => X.FaceAdj f.1 g.1) f g) :
    f.1 ∈ P.faces ↔ g.1 ∈ P.faces := by
  induction h with
  | refl _ => rfl
  | rel f g h =>
    have H {a b : {f : F // f ∈ Q}} (hab : X.FaceAdj a.1 b.1) (ha : a.1 ∈ P.faces) :
        b.1 ∈ P.faces := by
      rcases Finset.mem_union.mp (hQ b.2) with h|h
      · exact h
      · obtain ⟨i,hi,hb⟩ := Finset.mem_biUnion.mp h
        exact False.elim (G.noOldAdj i hi b.1 hb a.1 ha (FaceAdj.symm (X := X) _ _ hab))
    exact ⟨H h,H (FaceAdj.symm (X := X) _ _ h)⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem FreezeGroups.group_stable (i : I) (hi : i ∈ G.groups)
    {Q : Finset F} (hQ : Q ⊆ G.frozen.faces)
    {f g : {f : F // f ∈ Q}}
    (h : Relation.EqvGen (fun f g : {f : F // f ∈ Q} => X.FaceAdj f.1 g.1) f g) :
    f.1 ∈ G.faces i ↔ g.1 ∈ G.faces i := by
  induction h with
  | refl _ => rfl
  | rel f g h =>
    have H {a b : {f : F // f ∈ Q}} (hab : X.FaceAdj a.1 b.1) (ha : a.1 ∈ G.faces i) :
        b.1 ∈ G.faces i := by
      rcases Finset.mem_union.mp (hQ b.2) with h|h
      · exact False.elim (G.noOldAdj i hi a.1 ha b.1 h hab)
      · obtain ⟨j,hj,hb⟩ := Finset.mem_biUnion.mp h
        by_cases he : i = j
        · exact he.symm ▸ hb
        · exact False.elim (G.noCrossAdj i hi j hj he a.1 ha b.1 hb hab)
    exact ⟨H h,H (FaceAdj.symm (X := X) _ _ h)⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem FreezeGroups.bounded (hM : P.bounded X M) :
    G.frozen.bounded X M := by
  classical
  intro Q hQ hc
  by_cases h : Q.Nonempty
  · obtain ⟨f,hf⟩ := h
    rcases Finset.mem_union.mp (hQ hf) with h|h
    · apply hM Q _ hc
      intro g hg
      exact (G.old_stable hQ (hc ⟨f,hf⟩ ⟨g,hg⟩)).mp h
    · obtain ⟨i,hi,hif⟩ := Finset.mem_biUnion.mp h
      apply (Finset.card_le_card (show Q ⊆ G.faces i from fun g hg =>
        (G.group_stable i hi hQ (hc ⟨f,hf⟩ ⟨g,hg⟩)).mp hif)).trans (G.small i hi)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem FreezeGroups.isolated (hiso : P.isolated X) : G.frozen.isolated X := by
  intro f hf g hg ha
  rcases Finset.mem_union.mp hf with h|h
  · exact Finset.mem_union_left _ (hiso f h g hg ha)
  · obtain ⟨i,hi,hif⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,G.whole i hi f hif g hg ha⟩)

#print axioms FreezeGroups.gain
#print axioms FreezeGroups.bounded
end RandomThresholds.Pruning
