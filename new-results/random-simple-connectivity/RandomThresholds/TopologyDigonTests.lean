import RandomThresholds.TopologyMod2Fill

/-! Original triangle tests in the faithful folded-edge quotient. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F C : Type} (X : TriComplex V E F) (cls : V → C) [LinearOrder C]
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- A particular original triangle witnessing a genuine digon adjacency. -/
def DigonWitness (f : F) (a b : X.CrossEdge cls) : Prop :=
  X.crossLow cls a = X.crossLow cls b ∧ X.crossHigh cls a = X.crossHigh cls b ∧
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    (X.boundary f i).1 = a.1 ∧ (X.boundary f j).1 = b.1 ∧
    cls (X.start (X.boundary f k)) = cls (X.finish (X.boundary f k))

theorem digonAdj_iff_original_test (a b : X.CrossEdge cls) :
    X.digonAdj cls a b ↔ ∃ f : F, X.DigonWitness cls f a b := by
  constructor
  · rintro ⟨hlo,hhi,f,i,j,k,hij,hjk,hik,hi,hj,hk⟩
    exact ⟨f,hlo,hhi,i,j,k,hij,hjk,hik,hi,hj,hk⟩
  · rintro ⟨f,hlo,hhi,i,j,k,hij,hjk,hik,hi,hj,hk⟩
    exact ⟨hlo,hhi,f,i,j,k,hij,hjk,hik,hi,hj,hk⟩

theorem digonWitness_ne {f : F} {a b : X.CrossEdge cls}
    (h : X.DigonWitness cls f a b) : a ≠ b := by
  rintro rfl
  obtain ⟨_,_,i,j,k,hij,_,_,hi,hj,_⟩ := h
  exact hij (X.edge_inj f (hi.trans hj.symm))

theorem digonWitness_symm {f : F} {a b : X.CrossEdge cls}
    (h : X.DigonWitness cls f a b) : X.DigonWitness cls f b a := by
  obtain ⟨hl,hh,i,j,k,hij,hjk,hik,hi,hj,hk⟩ := h
  exact ⟨hl.symm,hh.symm,j,i,k,hij.symm,hik,hjk,hj,hi,hk⟩

/-- Any index of a crossing side of a particular witnessed digon is
one of its two crossing side indices. -/
theorem digonWitness_only_cross {f : F} {a b : X.CrossEdge cls}
    (h : X.DigonWitness cls f a b) (c : X.CrossEdge cls)
    (l : Fin 3) (hl : (X.boundary f l).1 = c.1) : c = a ∨ c = b := by
  obtain ⟨_,_,i,j,k,hij,hjk,hik,hi,hj,hk⟩ := h
  have hcases : l = i ∨ l = j ∨ l = k := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases hcases with rfl|rfl|rfl
  · exact Or.inl (Subtype.ext (hl.symm.trans hi))
  · exact Or.inr (Subtype.ext (hl.symm.trans hj))
  · exfalso
    apply c.2
    rcases H : X.boundary f l with ⟨e,u⟩
    have hc : e = c.1 := by simpa [H] using hl
    subst e
    cases u
    · simpa [H,start,finish,Dart.rev] using hk
    · simpa [H,start,finish,Dart.rev] using hk.symm

/-- One original test has exactly one unordered pair of crossing edges;
using it twice does not produce two independent equivalence generators. -/
theorem digonWitness_unique_pair {f : F} {a b c d : X.CrossEdge cls}
    (h : X.DigonWitness cls f a b) (h' : X.DigonWitness cls f c d) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hne := X.digonWitness_ne cls h'
  obtain ⟨_,_,i,j,_,_,_,_,hi,hj,_⟩ := h'
  have hc := X.digonWitness_only_cross cls h c i hi
  have hd := X.digonWitness_only_cross cls h d j hj
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> simp_all

/-- No three-class face is usable as an original digon test. -/
theorem digonWitness_not_trigon {f : F} {a b : X.CrossEdge cls}
    (h : X.DigonWitness cls f a b) :
    ¬ Function.Injective (fun i : Fin 3 => cls (X.start (X.boundary f i))) := by
  obtain ⟨_,_,i,j,k,_,_,_,_,_,hk⟩ := h
  intro H
  have heq : k = k+1 := H (hk.trans (congrArg cls (X.finish_boundary_cycle f k)))
  fin_cases k <;> contradiction

/-- Original two-class face tests, with proof that they actually
generate a digon equivalence between two distinct crossing edges. -/
abbrev DigonTest := {f : F // ∃ a b, X.DigonWitness cls f a b}

noncomputable def digonTestFirst (f : X.DigonTest cls) : X.CrossEdge cls :=
  Classical.choose f.2

noncomputable def digonTestSecond (f : X.DigonTest cls) : X.CrossEdge cls :=
  Classical.choose (Classical.choose_spec f.2)

theorem digonTest_witness (f : X.DigonTest cls) :
    X.DigonWitness cls f.1 (X.digonTestFirst cls f) (X.digonTestSecond cls f) :=
  Classical.choose_spec (Classical.choose_spec f.2)

/-- The graph of original tests is a genuine labelled multigraph, not
a simple graph that could discard parallel tests. -/
noncomputable def digonTestGraph : TriComplex (X.CrossEdge cls) (X.DigonTest cls) PEmpty.{1} where
  endpoint f s := if s then X.digonTestSecond cls f else X.digonTestFirst cls f
  endpoint_ne f := X.digonWitness_ne cls (X.digonTest_witness cls f)
  boundary f := PEmpty.elim f
  cyclic f := PEmpty.elim f
  edge_inj f := PEmpty.elim f
  corner_inj f := PEmpty.elim f

/-- The graph of actual tests has precisely the quotient's folded-edge
classes, even with arbitrarily many original parallel crossing edges. -/
theorem digonTestGraph_equiv_iff (a b : X.CrossEdge cls) :
    (X.digonTestGraph cls).graphSetoid.r a b ↔ (X.digonSetoid cls).r a b := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨f,ha,hb⟩ := h
      change X.digonTestFirst cls f = a at ha
      change X.digonTestSecond cls f = b at hb
      rw [← ha,← hb]
      exact .rel _ _ ((X.digonAdj_iff_original_test cls _ _).mpr ⟨f.1,X.digonTest_witness cls f⟩)
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨f,hf⟩ := (X.digonAdj_iff_original_test cls a b).mp h
      let t : X.DigonTest cls := ⟨f,a,b,hf⟩
      have hw := X.digonTest_witness cls t
      rcases X.digonWitness_unique_pair cls hf hw with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact .rel _ _ ⟨t,ha,hb⟩
      · exact .symm _ _ (.rel _ _ ⟨t,ha,hb⟩)
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

noncomputable def digonTestGraphClassEquiv : (X.digonTestGraph cls).GraphClass ≃ X.FoldedEdge cls where
  toFun := Quotient.map id (fun a b h => (X.digonTestGraph_equiv_iff cls a b).mp h)
  invFun := Quotient.map id (fun a b h => (X.digonTestGraph_equiv_iff cls a b).mpr h)
  left_inv a := Quotient.inductionOn a (fun _ => rfl)
  right_inv a := Quotient.inductionOn a (fun _ => rfl)

end TriComplex
end RandomThresholds
