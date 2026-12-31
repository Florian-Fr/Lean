import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
/-!
# Deterministic models for the random simple-connectivity thresholds

The model retains edge and triangular-cell identities, including parallel edges.
Vertex-link normalization is constructed as a quotient of incident edge germs.
The subsequent lemmas establish incidence and relative-support estimates directly
in this finite model. Topological realization and the global asymptotic theorem
are separate statements.
-/

set_option linter.unusedSectionVars false

namespace RandomThresholds

/-- A direction on an edge. The Boolean records its initial endpoint. -/
abbrev Dart (E : Type*) := E × Bool

/-- Reverse a directed edge. -/
def Dart.rev {E : Type*} (d : Dart E) : Dart E := (d.1, !d.2)

@[simp] theorem Dart.rev_rev {E : Type*} (d : Dart E) : d.rev.rev = d := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

/-- A triangular complex with explicit regular edge and face identities.  Edges
may be parallel but never loops. The cyclic boundary of each triangular cell
has distinct corners and edge identities. -/
structure TriComplex (V E F : Type*) where
  endpoint : E → Bool → V
  endpoint_ne : ∀ e, endpoint e false ≠ endpoint e true
  boundary : F → Fin 3 → Dart E
  cyclic : ∀ f i, endpoint (boundary f i).1 (!(boundary f i).2) =
    endpoint (boundary f (i + 1)).1 (boundary f (i + 1)).2
  edge_inj : ∀ f, Function.Injective (fun i => (boundary f i).1)
  corner_inj : ∀ f, Function.Injective
    (fun i => endpoint (boundary f i).1 (boundary f i).2)

namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

def start (d : Dart E) : V := X.endpoint d.1 d.2

def finish (d : Dart E) : V := X.start d.rev

@[simp] theorem start_rev (d : Dart E) : X.start d.rev = X.finish d := rfl
@[simp] theorem finish_rev (d : Dart E) : X.finish d.rev = X.start d := by
  simp [finish]

theorem start_ne_finish (d : Dart E) : X.start d ≠ X.finish d := by
  rcases d with ⟨e, b⟩
  cases b
  · exact X.endpoint_ne e
  · exact (X.endpoint_ne e).symm

/-- The two germs meeting at an oriented triangle corner are adjacent in the
vertex link. Edge direction determines the germ, not merely a neighboring
vertex label; hence parallel edges are treated separately. -/
def linkAdj (a b : Dart E) : Prop :=
  ∃ f i, a = (X.boundary f i).rev ∧ b = X.boundary f (i + 1)

theorem linkAdj_endpoint {a b : Dart E} (h : X.linkAdj a b) :
    X.start a = X.start b := by
  obtain ⟨f, i, rfl, rfl⟩ := h
  exact X.cyclic f i

/-- The same equivalence relation is used for isolated germs of graph-only
edges: in the absence of link adjacency they stay singleton classes. -/
def linkSetoid : Setoid (Dart E) where
  r := Relation.EqvGen X.linkAdj
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

theorem linkEquiv_endpoint {a b : Dart E} (h : X.linkSetoid.r a b) :
    X.start a = X.start b := by
  induction h with
  | rel _ _ h => exact X.linkAdj_endpoint h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hab hbc => exact hab.trans hbc

/-- The normalized vertices, one per connected component of an edge-germ link. -/
def NormalVertex := Quotient X.linkSetoid

def normalEndpoint (e : E) (b : Bool) : X.NormalVertex := Quotient.mk _ (e, b)

/-- Natural projection from the normalized vertex-link complex to the original
vertex labels. -/
def normalProjection : X.NormalVertex → V :=
  Quotient.lift X.start (fun _ _ h => X.linkEquiv_endpoint h)

@[simp] theorem project_normalEndpoint (e : E) (b : Bool) :
    X.normalProjection (X.normalEndpoint e b) = X.endpoint e b := rfl

/-- Vertex normalization changes only the vertex set. All edge and face
identities, including repeated triangular boundaries, are preserved. -/
def normalize : TriComplex X.NormalVertex E F where
  endpoint := X.normalEndpoint
  endpoint_ne e h := X.endpoint_ne e (congrArg X.normalProjection h)
  boundary := X.boundary
  cyclic f i := Quotient.sound (Relation.EqvGen.rel _ _ ⟨f, i, rfl, rfl⟩)
  edge_inj := X.edge_inj
  corner_inj f _i _j h := X.corner_inj f (congrArg X.normalProjection h)

@[simp] theorem normalize_boundary (f : F) (i : Fin 3) :
    X.normalize.boundary f i = X.boundary f i := rfl

/-- If every vertex is incident with an edge, normalization projects onto all
original vertices. -/
theorem normalProjection_surjective
    (h : ∀ v : V, ∃ d : Dart E, X.start d = v) :
    Function.Surjective X.normalProjection := by
  intro v
  obtain ⟨d, hd⟩ := h v
  exact ⟨Quotient.mk _ d, hd⟩

/-- Incidence of an edge identity in a face. -/
def incident (e : E) (f : F) : Prop := ∃ i : Fin 3, (X.boundary f i).1 = e

theorem incident_iff_existsUnique (e : E) (f : F) :
    X.incident e f ↔ ∃! i : Fin 3, (X.boundary f i).1 = e := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, hi, ?_⟩
    intro j hj
    exact X.edge_inj f (hj.trans hi.symm)
  · rintro ⟨i, hi, _⟩
    exact ⟨i, hi⟩

@[simp] theorem normalize_incident (e : E) (f : F) :
    X.normalize.incident e f ↔ X.incident e f := Iff.rfl

section Finite

variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq E]

open Classical in
noncomputable def degree (e : E) : ℕ :=
  (Finset.univ.filter (fun f => X.incident e f)).card

open Classical in
noncomputable def freeEdges : Finset E := Finset.univ.filter (fun e => X.degree e = 1)

open Classical in
noncomputable def zeroEdges : Finset E := Finset.univ.filter (fun e => X.degree e = 0)

/-- Euler characteristic for a finite regular triangular complex. -/
def chi (_Y : TriComplex V E F) : ℤ := (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F

open Classical in
noncomputable def incidentEdges (f : F) : Finset E :=
  Finset.univ.filter (fun e => X.incident e f)

/-- Each regular face has precisely three edge identities. -/
theorem card_incident_edges (f : F) : (X.incidentEdges f).card = 3 := by
  classical
  have heq : Finset.univ.filter (fun e => X.incident e f) =
      Finset.univ.image (fun i : Fin 3 => (X.boundary f i).1) := by
    ext e
    rw [Finset.mem_filter, Finset.mem_image]
    simp [incident]
  rw [incidentEdges, heq, Finset.card_image_of_injective _ (X.edge_inj f)]
  simp

theorem sum_degree :
    ∑ e : E, X.degree e = 3 * Fintype.card F := by
  classical
  simp only [degree, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter]
  change (∑ f : F, (X.incidentEdges f).card) = _
  simp_rw [card_incident_edges]
  simp [Nat.mul_comm]

/-- Link splitting preserves degree; all incidences are unchanged. -/
@[simp] theorem normalize_degree (e : E) : X.normalize.degree e = X.degree e := rfl

theorem chi_normalize [Fintype X.NormalVertex] :
    X.normalize.chi - X.chi = (Fintype.card X.NormalVertex : ℤ) - Fintype.card V := by
  simp only [chi]
  ring

theorem chi_le_normalize [Fintype X.NormalVertex]
    (h : ∀ v : V, ∃ d : Dart E, X.start d = v) :
    X.chi ≤ X.normalize.chi := by
  have hc := Fintype.card_le_of_surjective X.normalProjection (X.normalProjection_surjective h)
  simp only [chi]
  have hcI : (Fintype.card V : ℤ) ≤ Fintype.card X.NormalVertex := by exact_mod_cast hc
  omega

end Finite


section Chains

variable {K : Type*} [Field K]
variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V]

/-- The oriented boundary of an edge (false endpoint is initial). -/
def edgeBoundary (e : E) : V → K :=
  Pi.single (X.endpoint e true) 1 - Pi.single (X.endpoint e false) 1

/-- The edge vector with the sign prescribed by the dart. -/
def dartChain (_Y : TriComplex V E F) (d : Dart E) : E → K :=
  if d.2 then -Pi.single d.1 1 else Pi.single d.1 1

/-- Oriented edge boundary on the finite chain space. -/
noncomputable def boundary1 : (E → K) →ₗ[K] (V → K) where
  toFun x := ∑ e, x e • X.edgeBoundary e
  map_add' x y := by
    change (∑ e : E, (x e + y e) • X.edgeBoundary e) =
      (∑ e : E, x e • X.edgeBoundary e) + ∑ e : E, y e • X.edgeBoundary e
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ e : E, (a * x e) • X.edgeBoundary e) =
      a • ∑ e : E, x e • X.edgeBoundary e
    simp [smul_smul, Finset.smul_sum]

@[simp] theorem boundary1_single (e : E) :
    X.boundary1 (K := K) (Pi.single e 1) = X.edgeBoundary e := by
  classical
  change (∑ j : E, (Pi.single e (1 : K) : E → K) j • X.edgeBoundary j) = _
  simp [Pi.single_apply, Finset.sum_ite_eq']

theorem boundary1_dart (d : Dart E) :
    X.boundary1 (K := K) (X.dartChain d) =
      Pi.single (X.finish d) 1 - Pi.single (X.start d) 1 := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [dartChain, edgeBoundary, start, finish, Dart.rev, neg_sub]

/-- The oriented cellular boundary of a triangular face. -/
noncomputable def faceChain (f : F) : E → K := ∑ i, X.dartChain (X.boundary f i)

/-- Oriented triangular boundary map. -/
noncomputable def boundary2 : (F → K) →ₗ[K] (E → K) where
  toFun x := ∑ f, x f • X.faceChain f
  map_add' x y := by
    change (∑ f : F, (x f + y f) • X.faceChain f) =
      (∑ f : F, x f • X.faceChain f) + ∑ f : F, y f • X.faceChain f
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ f : F, (a * x f) • X.faceChain f) =
      a • ∑ f : F, x f • X.faceChain f
    simp [smul_smul, Finset.smul_sum]

theorem finish_boundary (f : F) (i : Fin 3) :
    X.finish (X.boundary f i) = X.start (X.boundary f (i + 1)) :=
  X.cyclic f i

@[simp] theorem boundary1_face (f : F) :
    X.boundary1 (K := K) (X.faceChain f) = 0 := by
  rw [faceChain, map_sum]
  simp_rw [boundary1_dart, finish_boundary]
  rw [Fin.sum_univ_three]
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h12 : (1 : Fin 3) + 1 = 2 := by decide
  have h20 : (2 : Fin 3) + 1 = 0 := by decide
  rw [h01, h12, h20]
  abel

/-- The two cellular boundary operators compose to zero. -/
theorem boundary1_boundary2 (x : F → K) :
    X.boundary1 (X.boundary2 x) = 0 := by
  change X.boundary1 (∑ f : F, x f • X.faceChain f) = 0
  simp only [map_sum, map_smul, boundary1_face, smul_zero, Finset.sum_const_zero]

/-- The triangular boundary matrix is independent of vertex splitting. -/
theorem normalize_faceChain [DecidableEq X.NormalVertex] (f : F) :
    X.normalize.faceChain (K := K) f = X.faceChain f := rfl

theorem normalize_boundary2 [DecidableEq X.NormalVertex] :
    X.normalize.boundary2 (K := K) = X.boundary2 := rfl

/-- In dimension two, the second homology chain kernel is preserved by
vertex-link normalization. -/
theorem normalize_cycleKernel [DecidableEq X.NormalVertex] :
    (X.normalize.boundary2 (K := K)).ker = (X.boundary2 (K := K)).ker := rfl

end Chains

section Density

variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq E]

/-- If every edge lies in at least two faces, incidence gives the closed-core
density inequality. -/
theorem closed_density (h : ∀ e : E, 2 ≤ X.degree e) :
    2 * Fintype.card E ≤ 3 * Fintype.card F := by
  classical
  have hh : (∑ _e : E, 2) ≤ ∑ e : E, X.degree e :=
    Finset.sum_le_sum (fun e _ => h e)
  rw [X.sum_degree] at hh
  simpa [Nat.mul_comm] using hh

/-- In the closed case the ordinary Euler identity is
`3v-e = 3χ + (2e-3f)`. -/
theorem euler_incidence_identity :
    3 * (Fintype.card V : ℤ) - Fintype.card E =
      3 * X.chi + (2 * (Fintype.card E : ℤ) - 3 * Fintype.card F) := by
  simp [chi]
  ring

/-- Equality core lemma: a closed complex of Euler characteristic at most one
and graph density at most three per non-base vertex must have Euler
characteristic one and every edge have degree two. This is the numerical
step in the projective-plane core argument. -/
theorem closed_equality
    (hdeg : ∀ e : E, 2 ≤ X.degree e)
    (hchi : X.chi ≤ 1)
    (hdense : (Fintype.card E : ℤ) ≤ 3 * ((Fintype.card V : ℤ) - 1)) :
    X.chi = 1 ∧ (Fintype.card E : ℤ) = 3 * ((Fintype.card V : ℤ) - 1) ∧
      ∀ e : E, X.degree e = 2 := by
  classical
  have hcl := X.closed_density hdeg
  have hclI : 2 * (Fintype.card E : ℤ) ≤ 3 * (Fintype.card F : ℤ) := by exact_mod_cast hcl
  have hi := X.euler_incidence_identity
  have hc : X.chi = 1 := by omega
  have he : (Fintype.card E : ℤ) = 3 * ((Fintype.card V : ℤ) - 1) := by omega
  have htotal : 3 * Fintype.card F = 2 * Fintype.card E := by omega
  refine ⟨hc, he, ?_⟩
  intro e
  by_contra hne
  have hlt : 2 < X.degree e := lt_of_le_of_ne (hdeg e) (Ne.symm hne)
  have hs : (∑ _a : E, 2) < ∑ a : E, X.degree a := by
    apply Finset.sum_lt_sum (fun a _ => hdeg a)
    exact ⟨e, Finset.mem_univ e, hlt⟩
  rw [X.sum_degree, htotal] at hs
  simp [Nat.mul_comm] at hs

/-- A finite normalized model has at least as many vertices when every
original vertex is incident to an edge. -/
theorem normalized_card_ge [Fintype X.NormalVertex]
    (h : ∀ v : V, ∃ d : Dart E, X.start d = v) :
    Fintype.card V ≤ Fintype.card X.NormalVertex :=
  Fintype.card_le_of_surjective X.normalProjection (X.normalProjection_surjective h)

end Density


/-! ### Normalization under inclusion of edge and face identities -/

/-- A map preserving oriented edge and face incidences. Inclusions of
subcomplexes are a special case. -/
structure CellMap {V' E' F' : Type*} (Y : TriComplex V' E' F') where
  vertex : V → V'
  edge : E → E'
  face : F → F'
  endpoint_comm : ∀ e b, Y.endpoint (edge e) b = vertex (X.endpoint e b)
  boundary_comm : ∀ f i, Y.boundary (face f) i =
    (edge (X.boundary f i).1, (X.boundary f i).2)

namespace CellMap

variable {X}
variable {YV YE YF : Type*} {Y : TriComplex YV YE YF}
variable (g : X.CellMap Y)

def dart (d : Dart E) : Dart YE := (g.edge d.1, d.2)

@[simp] theorem dart_rev (d : Dart E) : g.dart d.rev = (g.dart d).rev := rfl

theorem linkAdj_map {a b : Dart E} (h : X.linkAdj a b) :
    Y.linkAdj (g.dart a) (g.dart b) := by
  obtain ⟨f, i, rfl, rfl⟩ := h
  refine ⟨g.face f, i, ?_, ?_⟩
  · rw [g.boundary_comm]
    rfl
  · rw [g.boundary_comm]
    rfl

theorem linkEquiv_map {a b : Dart E} (h : X.linkSetoid.r a b) :
    Y.linkSetoid.r (g.dart a) (g.dart b) := by
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (g.linkAdj_map h)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Including a face family can join old link components, but cannot split
one. The map on normalized roles is induced by the actual edge-germ map. -/
def normalMap : X.NormalVertex → Y.NormalVertex :=
  Quotient.lift (fun a => Quotient.mk _ (g.dart a))
    (fun _ _ h => Quotient.sound (g.linkEquiv_map h))

@[simp] theorem normalMap_endpoint (e : E) (b : Bool) :
    g.normalMap (X.normalEndpoint e b) = Y.normalEndpoint (g.edge e) b := rfl

theorem normalMap_projection (x : X.NormalVertex) :
    Y.normalProjection (g.normalMap x) = g.vertex (X.normalProjection x) := by
  induction x using Quotient.inductionOn with
  | _ d =>
    rcases d with ⟨e, b⟩
    exact g.endpoint_comm e b

/-- The old normalized image has no more vertex copies than the old model. -/
theorem normalImage_card_le [Fintype X.NormalVertex] [DecidableEq Y.NormalVertex] :
    (Finset.univ.image g.normalMap).card ≤ Fintype.card X.NormalVertex := by
  exact Finset.card_image_le.trans_eq (Finset.card_univ)

theorem incident_map_iff (he : Function.Injective g.edge) (e : E) (f : F) :
    Y.incident (g.edge e) (g.face f) ↔ X.incident e f := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, he ?_⟩
    rw [g.boundary_comm] at hi
    exact hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [g.boundary_comm]
    exact congrArg g.edge hi

end CellMap

section RelativeIncidence

variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq E]

open Classical in
noncomputable def degreeIn (P : Finset F) (e : E) : ℕ :=
  (P.filter fun f => X.incident e f).card

theorem sum_degreeIn (P : Finset F) :
    ∑ e : E, X.degreeIn P e = 3 * P.card := by
  classical
  simp only [degreeIn, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter]
  change (∑ f ∈ P, (X.incidentEdges f).card) = _
  simp_rw [X.card_incident_edges]
  simp [Nat.mul_comm]

open Classical in
noncomputable def outsideEdges (old : Finset E) (P : Finset F) : Finset E :=
  Finset.univ.filter fun e => e ∉ old ∧ 0 < X.degreeIn P e

/-- Relative face incidences: every new edge with at least two incident
selected faces consumes two sides, and all incidences on old edges are
separately charged. -/
theorem relative_incidence_bound (old : Finset E) (P : Finset F)
    (h : ∀ e ∈ X.outsideEdges old P, 2 ≤ X.degreeIn P e) :
    2 * (X.outsideEdges old P).card + (∑ e ∈ old, X.degreeIn P e) ≤ 3 * P.card := by
  classical
  have hpt (e : E) :
      (if e ∈ X.outsideEdges old P then 2 else 0) +
        (if e ∈ old then X.degreeIn P e else 0) ≤ X.degreeIn P e := by
    by_cases ho : e ∈ old
    · simp [outsideEdges, ho]
    · by_cases hp : 0 < X.degreeIn P e
      · have hx : e ∈ X.outsideEdges old P := by simp [outsideEdges, ho, hp]
        simpa [hx, ho] using h e hx
      · simp [outsideEdges, ho, hp]
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hpt e)
  rw [Finset.sum_add_distrib, X.sum_degreeIn] at hm
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hm
  simpa [Nat.mul_comm] using hm

end RelativeIncidence

section Coefficients

variable {K : Type*} [Field K] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq V]

theorem dartChain_apply_same (d : Dart E) :
    (X.dartChain (K := K) d) d.1 = if d.2 then -1 else 1 := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [dartChain]

theorem dartChain_apply_ne (d : Dart E) {e : E} (h : d.1 ≠ e) :
    (X.dartChain (K := K) d) e = 0 := by
  rcases d with ⟨a, b⟩
  cases b <;> simp [dartChain, Ne.symm h]

theorem faceChain_apply_eq_zero_iff (f : F) (e : E) :
    (X.faceChain (K := K) f) e = 0 ↔ ¬ X.incident e f := by
  classical
  rw [faceChain, Finset.sum_apply]
  constructor
  · intro hz he
    obtain ⟨i, hi⟩ := he
    have hh : (∑ j : Fin 3, (X.dartChain (K := K) (X.boundary f j)) e) =
        X.dartChain (X.boundary f i) e := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        apply X.dartChain_apply_ne
        intro heq
        exact hj (X.edge_inj f (heq.trans hi.symm))
      · simp
    rw [hh, ← hi, X.dartChain_apply_same] at hz
    split at hz <;> norm_num at hz
  · intro hn
    apply Finset.sum_eq_zero
    intro i hi
    apply X.dartChain_apply_ne
    exact fun h => hn ⟨i, h⟩

/-- An edge with nonzero incidence in a cancelling relative chain cannot
have just one incident support face. This uses arbitrary fields, not just
mod-two parity. -/
theorem degreeIn_ge_two_of_boundary_zero (P : Finset F) (x : F → K)
    (hx : ∀ f, f ∈ P ↔ x f ≠ 0) {e : E}
    (hp : 0 < X.degreeIn P e) (hz : X.boundary2 x e = 0) :
    2 ≤ X.degreeIn P e := by
  classical
  by_contra hn
  have hc : X.degreeIn P e = 1 := by omega
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hc
  have hm : f ∈ P.filter (fun j => X.incident e j) := by rw [hf]; simp
  have hfP := (Finset.mem_filter.mp hm).1
  have hfi := (Finset.mem_filter.mp hm).2
  have heval : X.boundary2 x e = x f * X.faceChain f e := by
    change (∑ j : F, x j • X.faceChain j) e = _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_single f
    · intro j hj hne
      by_cases hjP : j ∈ P
      · have hjni : ¬ X.incident e j := by
          intro hji
          have hmem : j ∈ P.filter (fun a => X.incident e a) :=
            Finset.mem_filter.mpr ⟨hjP, hji⟩
          rw [hf, Finset.mem_singleton] at hmem
          exact hne hmem
        rw [(X.faceChain_apply_eq_zero_iff j e).mpr hjni, mul_zero]
      · have hxj : x j = 0 := by by_contra hh; exact hjP ((hx j).mpr hh)
        rw [hxj, zero_mul]
    · simp
  have hf0 : x f ≠ 0 := (hx f).mp hfP
  have hb0 : X.faceChain (K := K) f e ≠ 0 := by
    intro h
    exact ((X.faceChain_apply_eq_zero_iff (K := K) f e).mp h) hfi
  exact (mul_ne_zero hf0 hb0) (heval.symm.trans hz)

end Coefficients

end TriComplex

/-! ### Minimal relative cycles, rank one, and Euler deficit -/

section Relative

variable {K : Type*} [Field K] {F E H : Type*}
variable [AddCommGroup H] [Module K H]
variable [Fintype F] [Fintype E]
variable (A : (F → K) →ₗ[K] (E → K)) (B : A.ker →ₗ[K] H)

/-- Inclusion-minimal relative cycles with nonzero attaching boundary have
one-dimensional supporting cycle space.  This formulation works over any
field, including both rational and mod-two coefficients, and does not require
absolute H₂ to vanish. -/
theorem relative_cycle_scalar
    (w : A.ker) (hw : B w ≠ 0) (hfull : ∀ i, (w : F → K) i ≠ 0)
    (hmin : ∀ z : A.ker, (∃ i, (z : F → K) i = 0) → B z = 0) :
    ∀ z : A.ker, ∃ c : K, z = c • w := by
  classical
  have hneF : Nonempty F := by
    by_contra hn
    have : IsEmpty F := not_nonempty_iff.mp hn
    have hz : w = 0 := by
      apply Subtype.ext
      funext i
      exact isEmptyElim i
    exact hw (hz ▸ map_zero B)
  obtain ⟨i⟩ := hneF
  intro z
  let c : K := (z : F → K) i / (w : F → K) i
  have hcancel (j : F) :
      B (z - ((z : F → K) j / (w : F → K) j) • w) = 0 := by
    apply hmin
    refine ⟨j, ?_⟩
    change (z : F → K) j - ((z : F → K) j / (w : F → K) j) * (w : F → K) j = 0
    rw [div_mul_cancel₀ _ (hfull j), sub_self]
  have hB (j : F) : B z = ((z : F → K) j / (w : F → K) j) • B w := by
    have hh := hcancel j
    rw [map_sub, map_smul] at hh
    exact sub_eq_zero.mp hh
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext j
  change (z : F → K) j = c * (w : F → K) j
  have hratio : (z : F → K) j / (w : F → K) j = c :=
    smul_left_injective K hw ((hB j).symm.trans (hB i))
  exact (div_eq_iff (hfull j)).mp hratio

/-- The supporting relative kernel has dimension one. -/
theorem relative_cycle_finrank
    (w : A.ker) (hw : B w ≠ 0) (hfull : ∀ i, (w : F → K) i ≠ 0)
    (hmin : ∀ z : A.ker, (∃ i, (z : F → K) i = 0) → B z = 0) :
    Module.finrank K A.ker = 1 := by
  let f : K →ₗ[K] A.ker := LinearMap.lsmul K A.ker |>.flip w
  have hf : ∀ c, f c = c • w := fun _ => rfl
  have hwn : w ≠ 0 := fun h => hw (h ▸ map_zero B)
  have hi : Function.Injective f := by
    intro x y h
    exact smul_left_injective K hwn (by simpa only [hf] using h)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨c, hc⟩ := relative_cycle_scalar A B w hw hfull hmin z
    exact ⟨c, (hf c).trans hc.symm⟩
  have e := LinearEquiv.ofBijective f ⟨hi, hs⟩
  simpa using e.finrank_eq.symm

end Relative

section EulerDeficit

variable {K : Type*} [Field K]
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]

/-- The relative Euler inequality follows from surjectivity of the degree-one
boundary, a rank-one relative degree-two kernel, and the chain condition. -/
theorem relative_euler_le_one
    (d₂ : (F → K) →ₗ[K] (E → K))
    (d₁ : (E → K) →ₗ[K] (V → K))
    (hchain : d₁.comp d₂ = 0) (hzero : Function.Surjective d₁)
    (htwo : Module.finrank K d₂.ker = 1) :
    (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F ≤ 1 := by
  have hr : d₂.range ≤ d₁.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    have h := LinearMap.congr_fun hchain y
    exact h
  have hmono := Submodule.finrank_mono hr
  have h₁ := LinearMap.finrank_range_add_finrank_ker d₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker d₂
  rw [LinearMap.range_eq_top.mpr hzero, finrank_top] at h₁
  simp at h₁ h₂
  omega

/-- Flag relative closure deficit 3(k−1)−e cannot increase when the
normalized relative Euler inequality and the outside-edge incidence
inequality hold. -/
theorem flag_relative_deficit_nonincrease
    (kOld kImage kNew eOut fOut I eOld : ℤ)
    (hmerge : kImage ≤ kOld)
    (heuler : kNew - kImage - eOut + fOut ≤ 1)
    (hinc : 2 * eOut + I ≤ 3 * fOut) (hI : 3 ≤ I) :
    3 * (kNew - 1) - (eOld + eOut) ≤ 3 * (kOld - 1) - eOld := by omega

/-- The corresponding triangular-face deficit for the faithful LM quotient,
where the minimum nonzero boundary may be a parallel-edge digon. -/
theorem lm_relative_deficit_nonincrease
    (kOld kImage kNew eOut fOut I fOld : ℤ)
    (hmerge : kImage ≤ kOld)
    (heuler : kNew - kImage - eOut + fOut ≤ 1)
    (hinc : 2 * eOut + I ≤ 3 * fOut) (hI : 2 ≤ I) :
    2 * (kNew - 1) - (fOld + fOut) ≤ 2 * (kOld - 1) - fOld := by omega

end EulerDeficit
end RandomThresholds
