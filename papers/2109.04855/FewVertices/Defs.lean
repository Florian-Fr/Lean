module

public import TopComb.Prescribable.Complex
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SetFamily.Intersecting

@[expose] public section

/-! # Simplicial complexes specified by forbidden faces and their embeddings -/

noncomputable section
namespace FewVertices

open TopComb

variable {N D : ℕ}

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The complex of nonempty faces containing no forbidden set. -/
def sigmaF (F : Set (Finset (Fin (N+1)))) : Cx N where
  faces := {s | s.Nonempty ∧ ∀ t ∈ F, ¬ t ⊆ s}
  nonempty_of_mem _ hs := hs.1
  down_closed _ hs _ hsub hne := ⟨hne, fun t ht h => hs.2 t ht (h.trans hsub)⟩

/-- Nonempty sets that are absent from the complex. -/
def nonfaces (K : Cx N) : Set (Finset (Fin (N+1))) := {s | s.Nonempty ∧ s ∉ K.faces}

theorem cx_eq_of_faces_eq {K L : Cx N} (h : K.faces = L.faces) : K = L := by
  cases K
  cases L
  cases h
  rfl

@[simp] theorem sigmaF_nonfaces (K : Cx N) : sigmaF (nonfaces K) = K := by
  apply cx_eq_of_faces_eq
  ext s
  constructor
  · intro hs
    exact by_contra fun h => hs.2 s ⟨hs.1,h⟩ (Finset.Subset.refl s)
  · intro hs
    exact ⟨K.nonempty_of_mem s hs, fun t ht hts => ht.2 (K.down_closed s hs t hts ht.1)⟩

theorem sigmaF_antitone : Antitone (@sigmaF N · |>.faces) :=
  fun _ _ h _ hs => ⟨hs.1, fun t ht => hs.2 t (h ht)⟩

theorem space_mono {K L : Cx N} (h : K.faces ⊆ L.faces) : K.space ⊆ L.space :=
  fun _ hx => ⟨hx.1,hx.2.1,h hx.2.2⟩

theorem sigmaF_space_empty {F : Set (Finset (Fin (N+1)))} (h : ∅ ∈ F) :
    (sigmaF F).space = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hx.2.2.2 ∅ h (Finset.empty_subset _)

/-- An embedding into the Euclidean unit sphere of dimension D. -/
def EmbedsInSphere (K : Cx N) (D : ℕ) : Prop :=
  ∃ f : (Fin (N+1) → ℝ) → Point (D+1),
    ContinuousOn f K.space ∧ Set.MapsTo f K.space (Metric.sphere 0 1) ∧ Set.InjOn f K.space

/-- An embedding into Euclidean D-space. -/
def EmbedsIn (K : Cx N) (D : ℕ) : Prop :=
  ∃ f : (Fin (N+1) → ℝ) → Point D, ContinuousOn f K.space ∧ Set.InjOn f K.space

/-- An embedding by the affine extension of assigned vertex positions. -/
def EmbedsLinearly (K : Cx N) (D : ℕ) : Prop :=
  ∃ p : Fin (N+1) → Point D, Set.InjOn (fun x => ∑ v, x v • p v) K.space

/-- A sphere embedding whose face images avoid antipodal pairs and contain
the minor great-circle arc between any two of their points. -/
def EmbedsGeodesically (K : Cx N) (D : ℕ) : Prop :=
  ∃ f : (Fin (N+1) → ℝ) → Point (D+1),
    ContinuousOn f K.space ∧ Set.MapsTo f K.space (Metric.sphere 0 1) ∧ Set.InjOn f K.space ∧
    ∀ s ∈ K.faces, ∀ p ∈ f '' face s, ∀ q ∈ f '' face s,
      p ≠ -q ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, NormedSpace.normalize ((1-t) • p + t • q) ∈ f '' face s

theorem EmbedsGeodesically.embedsInSphere {K : Cx N} (h : EmbedsGeodesically K D) :
    EmbedsInSphere K D := by
  obtain ⟨f,hc,hm,hi,_⟩ := h
  exact ⟨f,hc,hm,hi⟩

theorem EmbedsGeodesically.mono {K L : Cx N} (h : EmbedsGeodesically L D) (hs : K.faces ⊆ L.faces) :
    EmbedsGeodesically K D := by
  obtain ⟨f,hc,hm,hi,hg⟩ := h
  have sub := space_mono hs
  exact ⟨f,hc.mono sub,hm.mono_left sub,hi.mono sub,fun s hmem => hg s (hs hmem)⟩

theorem EmbedsLinearly.embedsIn {K : Cx N} (h : EmbedsLinearly K D) : EmbedsIn K D := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const).continuousOn, hp⟩

theorem EmbedsGeodesically.of_space_empty {K : Cx N} (h : K.space = ∅) (D : ℕ) :
    EmbedsGeodesically K D := by
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
  · simp [h]
  · rw [h]
    exact Set.mapsTo_empty _ _
  · simp [h]
  · intro s hs
    exfalso
    obtain ⟨x,hx⟩ := face_nonempty (K.nonempty_of_mem s hs)
    simpa [h] using K.face_subset_space hs hx

theorem EmbedsLinearly.of_space_empty {K : Cx N} (h : K.space = ∅) (D : ℕ) :
    EmbedsLinearly K D := ⟨fun _ => 0, by simp [h]⟩

end FewVertices
