import HananiTutteGenusThree.UpperTransversal

/-!
# The disjoint union `K_k` of `k` copies of `K`

The graph `K_k` has darts `Fin k × Dart`, vertices `Fin k × KVertex` and edges
`Fin k × KEdge`; tails, reversal, edges and ends are those of `K`, componentwise. Drawings of
`K_k` in a topological space, and the properties `IsProper`, `IndependentlyEven` and
`IsEmbedding`, are defined exactly as for `K` (`UpperDrawing`, `UpperTransversal`).
-/

namespace HananiTutteGenusThree.Corollary

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Upper Set

/-- The vertices of `K_k`. -/
abbrev KkVertex (k : ℕ) : Type := Fin k × KVertex

/-- The edges of `K_k`. -/
abbrev KkEdge (k : ℕ) : Type := Fin k × KEdge

/-- The darts of `K_k`. -/
abbrev KkDart (k : ℕ) : Type := Fin k × Dart

variable {k : ℕ}

/-- The ends of an edge of `K_k`. -/
def kkEnds (e : KkEdge k) : KkVertex k × KkVertex k := ((e.1, (ends e.2).1), (e.1, (ends e.2).2))

/-- The vertex at which a dart of `K_k` starts. -/
def kkTail (d : KkDart k) : KkVertex k := (d.1, tail d.2)

/-- The reversal of darts of `K_k`. -/
def kkRev (d : KkDart k) : KkDart k := (d.1, rev d.2)

/-- The edge containing a dart of `K_k`. -/
def kkEdge (d : KkDart k) : KkEdge k := (d.1, d.2.1)

@[simp] theorem kkRev_kkRev (d : KkDart k) : kkRev (kkRev d) = d := by
  simp [kkRev]

/-- Two edges of `K_k` are independent if they have no common endpoint. -/
def KkIndependent (e f : KkEdge k) : Prop :=
  (kkEnds e).1 ≠ (kkEnds f).1 ∧ (kkEnds e).1 ≠ (kkEnds f).2 ∧ (kkEnds e).2 ≠ (kkEnds f).1 ∧
    (kkEnds e).2 ≠ (kkEnds f).2

/-- A drawing of `K_k` in a topological space: distinct vertex points and closed embedded arcs
between the ends of each edge, meeting no other vertex point. -/
structure KkDrawing (k : ℕ) (X : Type) [TopologicalSpace X] where
  site : KkVertex k → X
  site_injective : Function.Injective site
  arc : KkEdge k → C(unitInterval, X)
  arc_embedding : ∀ e, Topology.IsClosedEmbedding (arc e)
  arc_zero : ∀ e, arc e 0 = site (kkEnds e).1
  arc_one : ∀ e, arc e 1 = site (kkEnds e).2
  arc_vertex : ∀ e v t, arc e t = site v → v = (kkEnds e).1 ∨ v = (kkEnds e).2

namespace KkDrawing

variable {X : Type} [TopologicalSpace X] (Dr : KkDrawing k X)

/-- Every two independent edges meet in a finite set of even cardinality (to be used together
with `IsProper`, as for `K`). -/
def IndependentlyEven : Prop :=
  ∀ e f, KkIndependent e f →
    (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
      (range (Dr.arc e) ∩ range (Dr.arc f)).ncard % 2 = 0

/-- Two distinct edges meet exactly at their common endpoints. -/
def IsEmbedding : Prop :=
  ∀ e f, e ≠ f → range (Dr.arc e) ∩ range (Dr.arc f) =
    Dr.site '' {v | (v = (kkEnds e).1 ∨ v = (kkEnds e).2) ∧ (v = (kkEnds f).1 ∨ v = (kkEnds f).2)}

/-- Any two distinct edges meet in finitely many points, each the point of a common end or a
transversal crossing of exactly these two edges. -/
def IsProper : Prop :=
  ∀ e f, e ≠ f → (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
    ∀ x ∈ range (Dr.arc e) ∩ range (Dr.arc f),
      (∃ v, (v = (kkEnds e).1 ∨ v = (kkEnds e).2) ∧ (v = (kkEnds f).1 ∨ v = (kkEnds f).2) ∧
        x = Dr.site v) ∨
      (TransversalAt (range (Dr.arc e)) (range (Dr.arc f)) x ∧
        ∀ g, x ∈ range (Dr.arc g) → g = e ∨ g = f)

/-- Transport of a drawing along a homeomorphism. -/
def map {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y) : KkDrawing k Y where
  site v := φ (Dr.site v)
  site_injective := φ.injective.comp Dr.site_injective
  arc e := (φ : C(X, Y)).comp (Dr.arc e)
  arc_embedding e := φ.isClosedEmbedding.comp (Dr.arc_embedding e)
  arc_zero e := by simp [Dr.arc_zero]
  arc_one e := by simp [Dr.arc_one]
  arc_vertex e v t h := Dr.arc_vertex e v t (φ.injective (by simpa using h))

theorem map_range {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y) (e : KkEdge k) :
    range ((Dr.map φ).arc e) = φ '' range (Dr.arc e) := by
  change range (φ ∘ Dr.arc e) = _
  rw [range_comp]

theorem map_inter {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y) (e f : KkEdge k) :
    range ((Dr.map φ).arc e) ∩ range ((Dr.map φ).arc f) =
      φ '' (range (Dr.arc e) ∩ range (Dr.arc f)) := by
  rw [map_range, map_range, image_inter φ.injective]

theorem map_independentlyEven {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (h : Dr.IndependentlyEven) : (Dr.map φ).IndependentlyEven := by
  intro e f hef
  rw [map_inter]
  obtain ⟨h1, h2⟩ := h e f hef
  exact ⟨h1.image _, by rw [ncard_image_of_injective _ φ.injective]; exact h2⟩

theorem map_isEmbedding {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (h : Dr.IsEmbedding) : (Dr.map φ).IsEmbedding := by
  intro e f hef
  rw [map_inter, h e f hef, image_image]
  rfl

theorem map_isProper {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y) (h : Dr.IsProper) :
    (Dr.map φ).IsProper := by
  intro e f hef
  obtain ⟨hfin, hpts⟩ := h e f hef
  rw [map_inter]
  refine ⟨hfin.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases hpts x hx with ⟨v, h1, h2, rfl⟩ | ⟨ht, hg⟩
  · exact .inl ⟨v, h1, h2, rfl⟩
  · refine .inr ⟨?_, ?_⟩
    · rw [map_range, map_range]; exact ht.map φ
    · intro g hxg
      rw [map_range, φ.injective.mem_set_image] at hxg
      exact hg g hxg

end KkDrawing

end HananiTutteGenusThree.Corollary
