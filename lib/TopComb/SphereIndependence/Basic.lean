module

public import TopComb.Rigidity.Pseudomanifold
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner

/-!
# Independent sets in triangulated spheres

Problem 1.1 of arXiv:2608.05568 asks for the largest independent set in a triangulation
of the sphere, with or without a flag condition. Only singleton faces count as vertices.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.Rigidity

namespace TopComb.SphereIndependence

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {I : Finset ι} {d n : ℕ} {flag : Bool}

/-- A triangulation of the unit sphere in dimension `d`, hence of the `(d-1)`-sphere. -/
def Triangulates (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.faces.Finite ∧ Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- A set of actual vertices with no two distinct members forming an edge. -/
structure Independent (K : PreAbstractSimplicialComplex ι) (I : Finset ι) : Prop where
  mem : ∀ v ∈ I, {v} ∈ K
  nonedge : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ({v, w} : Finset ι) ∉ K

/-- Attained sizes of independent sets on `n` vertices. The Boolean parameter requests
a flag triangulation when set to `true`. The labels are natural numbers. -/
def sizes (flag : Bool) (d n : ℕ) : Set ℕ :=
  {r | ∃ K : PreAbstractSimplicialComplex ℕ, Triangulates K d ∧ (flag = true → K.IsFlag) ∧
    K.faceCount 0 = n ∧ ∃ I, Independent K I ∧ #I = r}

/-- The maximum `β(d,n)` for `false`, or `α(d,n)` for `true`, in Problem 1.1
of arXiv:2608.05568. The maximum is zero if there is no such triangulation. -/
noncomputable def maximum (flag : Bool) (d n : ℕ) : ℕ := sSup (sizes flag d n)

theorem Independent.card_le (hi : Independent K I) (hK : K.faces.Finite) :
    #I ≤ K.faceCount 0 := by
  rw [← ncard_vertices, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun v hv => hi.mem v hv) (finite_vertices hK)

theorem sizes_bounded (flag : Bool) (d n : ℕ) : BddAbove (sizes flag d n) := by
  refine ⟨n, ?_⟩
  rintro _ ⟨_, hK, _, rfl, _, hi, rfl⟩
  exact hi.card_le hK.1

theorem le_maximum {r : ℕ} (h : r ∈ sizes flag d n) : r ≤ maximum flag d n :=
  le_csSup (sizes_bounded flag d n) h

theorem maximum_mem (h : (sizes flag d n).Nonempty) : maximum flag d n ∈ sizes flag d n :=
  Nat.sSup_mem h (sizes_bounded flag d n)

/-- The induced complex on the complement of a set of vertices. -/
def outside (K : PreAbstractSimplicialComplex ι) (I : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {s | s ∈ K ∧ Disjoint s I}
  isRelLowerSet_faces := fun _ hs =>
    ⟨(K.isRelLowerSet_faces hs.1).1, fun _ ht hne =>
      ⟨(K.isRelLowerSet_faces hs.1).2 ht hne, hs.2.mono_left ht⟩⟩

omit [DecidableEq ι] in
theorem mem_outside {s : Finset ι} : s ∈ outside K I ↔ s ∈ K ∧ Disjoint s I := Iff.rfl

omit [DecidableEq ι] in
theorem outside_le (K : PreAbstractSimplicialComplex ι) (I : Finset ι) :
    outside K I ≤ K := fun _ h => h.1

omit [DecidableEq ι] in
theorem finite_outside (hK : K.faces.Finite) (I : Finset ι) :
    (outside K I).faces.Finite := hK.subset (outside_le K I)

omit [DecidableEq ι] in
theorem flag_outside (hf : K.IsFlag) (I : Finset ι) : (outside K I).IsFlag := by
  rw [isFlag_iff] at hf ⊢
  intro s hs h
  refine ⟨hf hs (fun _ ht hts hc => (h ht hts hc).1), disjoint_left.2 fun v hv => ?_⟩
  exact disjoint_singleton_left.1
    (h (singleton_nonempty v) (singleton_subset_iff.2 hv) (by simp)).2

theorem Independent.vertex_count (hi : Independent K I) (hK : K.faces.Finite) :
    (outside K I).faceCount 0 + #I = K.faceCount 0 := by
  have hv : Rigidity.vertices (outside K I) = Rigidity.vertices K \ I := by
    ext v
    rw [Rigidity.mem_vertices, mem_outside, disjoint_singleton_left]
    rfl
  rw [← ncard_vertices, ← ncard_vertices, hv, ← Set.ncard_coe_finset]
  exact Set.ncard_sdiff_add_ncard_of_subset (fun v hv => hi.mem v hv) (finite_vertices hK)

end TopComb.SphereIndependence
