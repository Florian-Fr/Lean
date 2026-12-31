import RandomThresholds.TopologyHalfFan
import RandomThresholds.TopologyGermDual

/-! Genuine corner-link cycles on normalized degree-two surfaces.
A cycle is a coefficient on each old vertex; seam cutting forces
precisely the touched vertices' coefficients to vanish. This gives the
exact normalized Euler-characteristic changes of contour cutting. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

def germCornerVertex (q : F × Fin 3) : V := X.finish (X.boundary q.1 q.2)

theorem germCornerVertex_prev (f : F) (i : Fin 3) :
    X.germCornerVertex (f,i-1) = X.start (X.boundary f i) := by
  unfold germCornerVertex
  rw [X.corner_finish_eq_next]
  have H : i-1+1=i := by fin_cases i <;> rfl
  rw [H]
  rfl

/-- Assignment of coefficients to old graph vertices produces a genuine
corner coefficient chain. -/
def germChainOfVertex (z : V → ZMod 2) (q : F × Fin 3) : ZMod 2 := z (X.germCornerVertex q)

theorem germChainOfVertex_contribution (z : V → ZMod 2) (d : Dart E) (f : F) :
    X.germFaceContribution (X.germChainOfVertex z) d f =
      if X.incident d.1 f then z (X.start d) else 0 := by
  classical
  split
  · obtain ⟨i,hi⟩ := ‹X.incident d.1 f›
    have H := X.germFaceContribution_side (X.germChainOfVertex z) f i
    rcases he : X.boundary f i with ⟨e,b⟩
    rw [he] at H hi
    rcases d with ⟨e',s⟩
    change e=e' at hi
    subst e'
    cases b <;> cases s
    · rw [H.1]
      change z (X.germCornerVertex (f,i-1)) = z (X.start (e,false))
      rw [X.germCornerVertex_prev,he]
    · rw [show (e,true)=Dart.rev ((e,false) : Dart E) by rfl,H.2]
      change z (X.germCornerVertex (f,i)) = z (X.start (e,true))
      simp [germCornerVertex,he,start,finish,Dart.rev]
    · rw [show (e,false)=Dart.rev ((e,true) : Dart E) by rfl,H.2]
      change z (X.germCornerVertex (f,i)) = z (X.start (e,false))
      simp [germCornerVertex,he,start,finish,Dart.rev]
    · rw [H.1]
      change z (X.germCornerVertex (f,i-1)) = z (X.start (e,true))
      rw [X.germCornerVertex_prev,he]
  · exact X.germFaceContribution_nonincident _ _ _ ‹_›

theorem germChainOfVertex_cycle_iff (z : V → ZMod 2) :
    X.germGraph.boundary1 (K:=ZMod 2) (X.germChainOfVertex z) = 0 ↔
      ∀ d : Dart E, (X.degree d.1 : ZMod 2) * z (X.start d) = 0 := by
  have H (d : Dart E) : (X.germGraph.boundary1 (K:=ZMod 2) (X.germChainOfVertex z)) d =
      (X.degree d.1 : ZMod 2) * z (X.start d) := by
    rw [X.germ_boundary_apply]
    simp only [X.germChainOfVertex_contribution,← Finset.sum_filter,Finset.sum_const]
    simp [nsmul_eq_mul,degree]
  constructor
  · intro h d; rw [← H,h]; rfl
  · intro h; funext d; exact (H d).trans (h d)

/-- Pick a corner coefficient at each germ via a genuine incident
triangle; degree one/two cycle equations ensure independence of choice. -/
noncomputable def germChosenValue
    (he : ∀ e : E, ∃ f : F, X.incident e f) (x : F × Fin 3 → ZMod 2) (d : Dart E) : ZMod 2 :=
  X.germFaceContribution x d (Classical.choose (he d.1))

theorem germChosenValue_agrees
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hp : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (x : F × Fin 3 → ZMod 2) (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0)
    (d : Dart E) (f : F) (hf : X.incident d.1 f) :
    X.germChosenValue he x d = X.germFaceContribution x d f := by
  unfold germChosenValue
  let g := Classical.choose (he d.1)
  have hg := Classical.choose_spec (he d.1)
  by_cases h : g=f
  · rw [show Classical.choose (he d.1)=f from h]
  · rcases hp d.1 with hd|hd
    · rw [X.germFaceContribution_free x hx d g hg hd,X.germFaceContribution_free x hx d f hf hd]
    · exact X.germFaceContribution_two x hx d g f hg hf h hd

theorem germChosenValue_equiv
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hp : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (x : F × Fin 3 → ZMod 2) (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0)
    (d e : Dart E) (h : X.linkSetoid.r d e) :
    X.germChosenValue he x d = X.germChosenValue he x e := by
  induction h with
  | rel d e h =>
    obtain ⟨f,i,rfl,rfl⟩ := h
    rw [X.germChosenValue_agrees he hp x hx (X.boundary f i).rev f ⟨i,rfl⟩,
      X.germChosenValue_agrees he hp x hx _ f ⟨i+1,rfl⟩,
      (X.germFaceContribution_side x f i).2,
      (X.germFaceContribution_side x f (i+1)).1]
    have H : i+1-1=i := by fin_cases i <;> rfl
    rw [H]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Real normalized links make every genuine link cycle an assignment of
one coefficient to each original vertex. -/
theorem germCycle_vertex_coeff
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hp : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hv : ∀ v : V, ∃ d : Dart E, X.start d = v)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (x : F × Fin 3 → ZMod 2) (hx : X.germGraph.boundary1 (K:=ZMod 2) x = 0) :
    ∃ z : V → ZMod 2, x = X.germChainOfVertex z := by
  let z (v : V) := X.germChosenValue he x (Classical.choose (hv v))
  refine ⟨z,?_⟩
  funext q
  rcases q with ⟨f,j⟩
  let d := (X.boundary f j).rev
  have hd : X.start d = X.germCornerVertex (f,j) := X.start_rev _
  have h : X.start (Classical.choose (hv (X.germCornerVertex (f,j)))) = X.start d :=
    (Classical.choose_spec (hv (X.germCornerVertex (f,j)))).trans hd.symm
  change x (f,j) = X.germChosenValue he x (Classical.choose (hv (X.germCornerVertex (f,j))))
  rw [X.germChosenValue_equiv he hp x hx _ d (hconn _ _ h),
    X.germChosenValue_agrees he hp x hx d f ⟨j,rfl⟩]
  exact (X.germFaceContribution_side x f j).2.symm

end TriComplex
end RandomThresholds
