import RandomThresholds.PruningCleanFamily

/-! Assemble an arbitrary finite indexed family of actual clean discs
into the pivot-indexed genuine simultaneous phase. No additional
intersection choice or orientation assumption is required. -/
namespace RandomThresholds.Pruning
open Finset TriComplex SimpleGraph
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F J : Type} [Fintype V] [Fintype E] [Fintype F] [Fintype J]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [Nonempty J] [Nonempty E]
variable (X : TriComplex V E F) {M : ℕ} (A : ActiveConfig X M) (L : ℕ)

structure IndexedCleanDisks where
  patch : J→CappedPatch X
  faceInj : ∀ j, Function.Injective (patch j).g.face
  edgeInj : ∀ j, Function.Injective (patch j).g.edge
  edgesOld : ∀ j e, (patch j).g.edge e∈A.state.edges
  diskOld : ∀ j f, f≠(patch j).cap → (patch j).g.face f∈A.state.faces
  disk : J→Finset F
  disk_spec : ∀ j f, f∈disk j ↔ ∃ u : (patch j).F', u≠(patch j).cap ∧ (patch j).g.face u=f
  disjoint : ∀ i j, i≠j → Disjoint (disk i) (disk j)
  size : ∀ j, (disk j).card≤L
  three : ∀ j, 3≤(disk j).card
  connected : ∀ j, (exclusiveDual (fun e (f : {f : F // f∈disk j}) => X.incident e f.1)).Connected
  internal : ∀ j (f g : {f : F // f∈disk j}), f≠g→∀ e,
    X.incident e f.1 → X.incident e g.1 → X.degreeIn A.state.faces e≤2
  active : ∀ j f, f∈disk j → f∉A.frozen.faces

variable {X A L} (B : IndexedCleanDisks (J:=J) X A L)

def IndexedCleanDisks.pivot (j : J) : OldFace A.state :=
  ⟨(B.patch j).g.face (B.patch j).pivot,B.diskOld j _ (B.patch j).different.symm⟩

theorem IndexedCleanDisks.pivot_mem (j : J) : (B.pivot j).1∈B.disk j :=
  (B.disk_spec j _).mpr ⟨_,(B.patch j).different.symm,rfl⟩

theorem IndexedCleanDisks.pivot_inj : Function.Injective B.pivot := by
  intro i j he
  by_contra hne
  exact disjoint_left.mp (B.disjoint i j hne) (B.pivot_mem i) (he.symm ▸ B.pivot_mem j)

def IndexedCleanDisks.pivots : Finset (OldFace A.state) := univ.image B.pivot

theorem IndexedCleanDisks.pivots_card : B.pivots.card=Fintype.card J := by
  rw [IndexedCleanDisks.pivots,card_image_of_injective _ B.pivot_inj,card_univ]

def IndexedCleanDisks.index (f : OldFace A.state) : J :=
  if h : f∈B.pivots then Classical.choose (mem_image.mp h) else Classical.choice inferInstance

theorem IndexedCleanDisks.index_pivot (f : OldFace A.state) (hf : f∈B.pivots) :
    B.pivot (B.index f)=f := by
  simp only [IndexedCleanDisks.index,hf,dite_true]
  exact (Classical.choose_spec (mem_image.mp hf)).2

def IndexedCleanDisks.labels : CleanFamilyLabels X A.state where
  P := B.pivots
  patch f := B.patch (B.index f)
  pivotLabel f hf := congrArg Subtype.val (B.index_pivot f hf)
  faceInj f _ := B.faceInj (B.index f)
  edgeInj f _ := B.edgeInj (B.index f)
  edgesOld f _ := B.edgesOld (B.index f)
  diskOld f _ := B.diskOld (B.index f)

theorem IndexedCleanDisks.disk_labels (f : OldFace A.state) :
    (B.labels.disk f).image Subtype.val = B.disk (B.index f) := by
  classical
  ext g
  constructor
  · intro hg
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hg
    exact (B.disk_spec _ _).mpr ((B.labels.mem_disk f t).mp ht)
  · intro hg
    obtain ⟨u,hu,he⟩ := (B.disk_spec _ _).mp hg
    let t : OldFace A.state := ⟨g,he ▸ B.diskOld _ u hu⟩
    exact mem_image.mpr ⟨t,(B.labels.mem_disk f t).mpr ⟨u,hu,he⟩,rfl⟩

theorem IndexedCleanDisks.disk_labels_card (f : OldFace A.state) :
    (B.labels.disk f).card = (B.disk (B.index f)).card := by
  rw [← B.disk_labels f,card_image_of_injective _ Subtype.val_injective]

theorem IndexedCleanDisks.incidence : B.labels.CleanFamilyIncidence L where
  disjoint := by
    intro f hf g hg hne
    have hidx : B.index f≠B.index g := fun he=>hne
      ((B.index_pivot f hf).symm.trans ((congrArg B.pivot he).trans (B.index_pivot g hg)))
    apply Finset.disjoint_left.mpr
    intro t ht hu
    exact disjoint_left.mp (B.disjoint _ _ hidx)
      (B.disk_labels f ▸ mem_image_of_mem Subtype.val ht)
      (B.disk_labels g ▸ mem_image_of_mem Subtype.val hu)
  diskSize f _ := (B.disk_labels_card f).le.trans (B.size _)
  diskThree f _ := (B.three _).trans (B.disk_labels_card f).ge
  connected f _ := by
    rw [B.disk_labels]
    exact B.connected _
  internalDegree f _ := by
    rw [B.disk_labels]
    exact B.internal _

include B in
theorem IndexedCleanDisks.goodFamily :
    ∃ C : GoodLeafFamily X A L, C.C.P.card=Fintype.card J := by
  classical
  have hne : B.labels.P.Nonempty := by
    change B.pivots.Nonempty
    exact ⟨B.pivot (Classical.choice inferInstance),mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨C,hC⟩ := goodLeafFamily_of_labels A B.labels B.incidence hne (by
    intro i _ j hj
    exact B.active _ _ (B.disk_labels i ▸ mem_image_of_mem Subtype.val hj))
  exact ⟨C,by rw [hC]; exact B.pivots_card⟩

#print axioms IndexedCleanDisks.goodFamily
end
end RandomThresholds.Pruning
