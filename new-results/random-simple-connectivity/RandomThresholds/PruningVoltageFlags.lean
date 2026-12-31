import RandomThresholds.PruningVoltageRealization

/-! Exact local incidence lifting for barycentric simplicial flags. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex

variable {V E F G : Type*} [Group G]
variable (X : TriComplex V E F) (φ : E → G)
variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)

/-- Two cells share a flag, including equality. -/
def FlagPair : Cell V E F → Cell V E F → Prop
  | .vertex v,.vertex w => v = w
  | .edge e,.edge k => e = k
  | .face f,.face t => f = t
  | .vertex v,.edge e | .edge e,.vertex v => ∃ b, X.endpoint e b = v
  | .edge e,.face f | .face f,.edge e => ∃ j, (X.boundary f j).1 = e
  | .vertex v,.face f | .face f,.vertex v => ∃ j, X.start (X.boundary f j) = v

theorem flagPair_refl (c : Cell V E F) : X.FlagPair c c := by cases c <;> rfl

theorem flagPair_symm {c d : Cell V E F} (h : X.FlagPair c d) : X.FlagPair d c := by
  cases c <;> cases d <;> first | exact h | exact h.symm

variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq G]

theorem generator_pair {s : Finset (Cell V E F)} (hs : X.flagGenerator s)
    {c d : Cell V E F} (hc : c ∈ s) (hd : d ∈ s) : X.FlagPair c d := by
  rcases hs with ⟨z,rfl⟩|⟨e,b,rfl⟩|⟨f,j,b,rfl⟩
  · simp only [Finset.mem_singleton] at hc hd
    subst c; subst d
    exact X.flagPair_refl z
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
    all_goals first | exact X.flagPair_refl _ | exact ⟨b,rfl⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl
    all_goals first | exact X.flagPair_refl _ | exact ⟨b,rfl⟩ | exact ⟨j,rfl⟩ |
      exact (X.corner_of_side f j b).imp (fun _ h => h.symm)

theorem simplex_pair {s : Finset (Cell V E F)} (hs : s ∈ X.barycentric)
    {c d : Cell V E F} (hc : c ∈ s) (hd : d ∈ s) : X.FlagPair c d := by
  obtain ⟨t,ht,hst⟩ := hs.2
  exact X.generator_pair ht (hst hc) (hst hd)

theorem flagPair_project_eq {c d : LiftCell (G := G) (V := V) (E := E) (F := F)}
    (h : (X.voltageCover φ hφ).FlagPair c d) (he : cellProject c = cellProject d) : c = d := by
  cases c <;> cases d
  all_goals first | exact congrArg Cell.vertex h | exact congrArg Cell.edge h | exact congrArg Cell.face h | cases he

theorem endpoint_label (e : G × E) (b : Bool) :
    ((X.voltageCover φ hφ).endpoint e b).2 = X.endpoint e.2 b := rfl

theorem boundary_label (f : G × F) (j : Fin 3) :
    projectCoverDart ((X.voltageCover φ hφ).boundary f j) = X.boundary f.2 j := rfl

theorem corner_label (f : G × F) (j : Fin 3) :
    ((X.voltageCover φ hφ).start ((X.voltageCover φ hφ).boundary f j)).2 =
      X.start (X.boundary f.2 j) := rfl

/-- Base vertex determines which endpoint of a given base edge it is. -/
theorem endpoint_bool_unique (e : E) {b c : Bool} (he : X.endpoint e b = X.endpoint e c) : b = c := by
  cases b <;> cases c <;> first | rfl | exact False.elim (X.endpoint_ne e he) |
    exact False.elim (X.endpoint_ne e he.symm)

/-- Fix a lifted cell c. Any two flag partners over the same base
cell are the same actual lifted cell. -/
theorem lifted_flag_partner_unique
    {c d e : LiftCell (G := G) (V := V) (E := E) (F := F)}
    (hd : (X.voltageCover φ hφ).FlagPair c d)
    (he : (X.voltageCover φ hφ).FlagPair c e)
    (hp : cellProject d = cellProject e) : d = e := by
  let Y := X.voltageCover φ hφ
  cases c <;> cases d <;> cases e <;> try cases hp
  case vertex.vertex.vertex v d e =>
    exact congrArg Cell.vertex (hd.symm.trans he)
  case edge.edge.edge v d e =>
    exact congrArg Cell.edge (hd.symm.trans he)
  case face.face.face v d e =>
    exact congrArg Cell.face (hd.symm.trans he)
  case vertex.edge.edge v d e =>
    obtain ⟨b,hb⟩ := hd
    obtain ⟨c,hc⟩ := he
    have hel := Cell.edge.inj hp
    have hbc : b = c := X.endpoint_bool_unique d.2
      ((congrArg Prod.snd (hb.trans hc.symm)).trans (congrArg (fun k => X.endpoint k c) hel.symm))
    subst c
    have hde := X.liftDart_unique φ hφ v.1 (d.2,b) (d,b) rfl (by
      change Y.endpoint d b = _
      rw [hb]; exact Prod.ext rfl (congrArg Prod.snd hb).symm)
    have hdf := X.liftDart_unique φ hφ v.1 (d.2,b) (e,b)
      (by exact Prod.ext hel.symm rfl) (by
      change Y.endpoint e b = _
      rw [hc]; exact Prod.ext rfl (congrArg Prod.snd hb).symm)
    exact congrArg Cell.edge (congrArg Prod.fst (hde.trans hdf.symm))
  case edge.vertex.vertex k d e =>
    obtain ⟨b,hb⟩ := hd
    obtain ⟨c,hc⟩ := he
    have hel := Cell.vertex.inj hp
    have hbc : b = c := X.endpoint_bool_unique k.2
      ((congrArg Prod.snd hb).trans (hel.trans (congrArg Prod.snd hc).symm))
    subst c
    exact congrArg Cell.vertex (hb.symm.trans hc)
  case face.edge.edge f d e =>
    obtain ⟨i,hi⟩ := hd
    obtain ⟨j,hj⟩ := he
    have hij : i = j := X.edge_inj f.2
      ((congrArg Prod.snd hi).trans ((Cell.edge.inj hp).trans (congrArg Prod.snd hj).symm))
    subst j
    exact congrArg Cell.edge (hi.symm.trans hj)
  case face.vertex.vertex f d e =>
    obtain ⟨i,hi⟩ := hd
    obtain ⟨j,hj⟩ := he
    have hij : i = j := X.corner_inj f.2
      ((congrArg Prod.snd hi).trans ((Cell.vertex.inj hp).trans (congrArg Prod.snd hj).symm))
    subst j
    exact congrArg Cell.vertex (hi.symm.trans hj)
  case edge.face.face k d e =>
    obtain ⟨i,hi⟩ := hd
    obtain ⟨j,hj⟩ := he
    have hf : d.2 = e.2 := Cell.face.inj hp
    have hij : i = j := X.edge_inj d.2
      ((congrArg Prod.snd (hi.trans hj.symm)).trans (congrArg (fun f => (X.boundary f j).1) hf.symm))
    subst j
    obtain ⟨g,hg,hu⟩ := X.face_lift_unique_side φ hφ d.2 i k.1
    have h₁ : Y.boundary (d.1,d.2) i = ((k.1,(X.boundary d.2 i).1),(X.boundary d.2 i).2) := by
      apply Prod.ext
      · exact hi.trans (Prod.ext rfl (congrArg Prod.snd hi).symm)
      · rfl
    have h₂ : Y.boundary (e.1,d.2) i = ((k.1,(X.boundary d.2 i).1),(X.boundary d.2 i).2) := by
      rw [hf]
      apply Prod.ext
      · exact hj.trans (Prod.ext rfl (congrArg Prod.snd hj).symm)
      · rfl
    exact congrArg Cell.face (Prod.ext ((hu d.1 h₁).trans (hu e.1 h₂).symm) hf)
  case vertex.face.face v d e =>
    obtain ⟨i,hi⟩ := hd
    obtain ⟨j,hj⟩ := he
    have hf : d.2 = e.2 := Cell.face.inj hp
    have hij : i = j := X.corner_inj d.2
      ((congrArg Prod.snd (hi.trans hj.symm)).trans (congrArg (fun f => X.start (X.boundary f j)) hf.symm))
    subst j
    obtain ⟨g,hg,hu⟩ := X.face_lift_unique_corner φ hφ d.2 i v.1
    have h₁ : Y.start (Y.boundary (d.1,d.2) i) = (v.1,X.start (X.boundary d.2 i)) :=
      hi.trans (Prod.ext rfl (congrArg Prod.snd hi).symm)
    have h₂ : Y.start (Y.boundary (e.1,d.2) i) = (v.1,X.start (X.boundary d.2 i)) := by
      rw [hf]
      exact hj.trans (Prod.ext rfl (congrArg Prod.snd hj).symm)
    exact congrArg Cell.face (Prod.ext ((hu d.1 h₁).trans (hu e.1 h₂).symm) hf)

#print axioms simplex_pair
#print axioms lifted_flag_partner_unique
end RandomThresholds.TriComplex
