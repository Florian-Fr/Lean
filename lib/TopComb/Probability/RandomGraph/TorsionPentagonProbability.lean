module

public import TopComb.Probability.RandomGraph.PentagonPattern
public import TopComb.Probability.RandomGraph.TorsionPatternProbability

@[expose] public section

/-! # Exact Bernoulli probability of the isolated pentagon

Use the actual coordinate space of all `(d+1)`-subsets of a fixed finite
vertex type. The event that the five designated facets are present and every
other coface of the designated ridges is absent has probability
`p^5*(1-p)^(5*(n-d-2))`. An induced vertex set containing none of the
specified ridges reads only coordinates disjoint from both pattern sets.
-/

noncomputable section

open Finset
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The index type of possible `d`-simplices, not all subsets. -/
abbrev PossibleDFace (V : Type*) (d : ℕ) := {U : Finset V // U.card = d+1}

/-- Regard a finite family of `(d+1)`-sets as a family of Bernoulli coordinate indices. -/
def liftDFaces (d : ℕ) (D : Finset (Finset V))
    (hD : ∀ U ∈ D, U.card = d+1) : Finset (PossibleDFace V d) :=
  D.attach.map (⟨(fun U : {U : Finset V // U ∈ D} =>
      (⟨U.val,hD U.val U.property⟩ : PossibleDFace V d)), by
        intro a b h
        apply Subtype.ext
        exact congrArg (fun x : PossibleDFace V d => x.val) h⟩ :
      {U : Finset V // U ∈ D} ↪ PossibleDFace V d)

omit [DecidableEq V] [Fintype V] in
@[simp] theorem card_liftDFaces (d : ℕ) (D : Finset (Finset V)) (hD) :
    (liftDFaces d D hD).card = D.card := by simp [liftDFaces]

omit [DecidableEq V] [Fintype V] in
@[simp] theorem mem_liftDFaces (d : ℕ) (D : Finset (Finset V)) (hD)
    (U : PossibleDFace V d) : U ∈ liftDFaces d D hD ↔ U.val ∈ D := by
  unfold liftDFaces
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨s,_,hs⟩
    have hh : s.val = U.val := congrArg Subtype.val hs
    exact hh ▸ s.property
  · intro h
    apply Finset.mem_map.mpr
    refine ⟨⟨U.val,h⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl

variable (C : Finset V) (v : Fin 5 → V)

/-- The five distinguished facets as sets. -/
def pentagonPresent : Finset (Finset V) := univ.image (pentagonFacet C v)

omit [Fintype V] in
@[simp] theorem mem_pentagonPresent {U : Finset V} :
    U ∈ pentagonPresent C v ↔ ∃ i, pentagonFacet C v i = U := by
  simp [pentagonPresent]

omit [Fintype V] in
theorem card_pentagonPresent (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) :
    (pentagonPresent C v).card = 5 := by
  rw [pentagonPresent, card_image_of_injective _ (pentagonFacet_injective hv hC)]
  simp

theorem pentagonPresent_disjoint_forbidden :
    Disjoint (pentagonPresent C v) (pentagonForbidden C v) := by
  apply Finset.disjoint_left.mpr
  intro U hP hF
  obtain ⟨i,hi⟩ := (mem_pentagonPresent C v).mp hP
  exact (mem_pentagonForbidden.mp hF).2.2 i hi.symm

/-- Exact coordinate families for the isolation event. -/
def pentagonPresentDFaces (d : ℕ) (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (hCd : C.card+2 = d) : Finset (PossibleDFace V d) :=
  liftDFaces d (pentagonPresent C v) (fun U hU => by
    obtain ⟨i,hi⟩ := (mem_pentagonPresent C v).mp hU
    rw [←hi,card_pentagonFacet hv hC]; omega)

/-- The coordinates that must be absent: the other cofaces of the five designated ridges. -/
def pentagonForbiddenDFaces (d : ℕ) (hCd : C.card+2 = d) : Finset (PossibleDFace V d) :=
  liftDFaces d (pentagonForbidden C v) (fun U hU => by
    have hcard := (mem_pentagonForbidden.mp hU).1
    omega)

theorem pentagonDFaces_disjoint (d : ℕ) (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (hCd : C.card+2 = d) :
    Disjoint (pentagonPresentDFaces C v d hv hC hCd) (pentagonForbiddenDFaces C v d hCd) := by
  apply Finset.disjoint_left.mpr
  intro U hP hF
  have hPV : U.val ∈ pentagonPresent C v := by simpa [pentagonPresentDFaces] using hP
  have hFV : U.val ∈ pentagonForbidden C v := by simpa [pentagonForbiddenDFaces] using hF
  exact Finset.disjoint_left.mp (pentagonPresent_disjoint_forbidden C v) hPV hFV

/-- Exact probability of the isolated pentagon, in Bernoulli independent
sampling of possible dimension-`d` faces. -/
theorem pentagonIsolationProb_eq (p : ℝ) (d : ℕ) (hv : Function.Injective v)
    (hC : ∀ i, v i ∉ C) (hCd : C.card+2 = d) :
    prescribedPatternProb p (pentagonPresentDFaces C v d hv hC hCd)
      (pentagonForbiddenDFaces C v d hCd) =
      p^5 * (1-p)^(5*(Fintype.card V-d-2)) := by
  rw [prescribedPatternProb_eq _ _ _ (pentagonDFaces_disjoint C v d hv hC hCd)]
  simp [pentagonPresentDFaces, pentagonForbiddenDFaces, card_pentagonPresent C v hv hC,
    card_pentagonForbidden hv hC hCd]

/-- The possible `d`-faces supported on W. -/
def inducedDFaceCoords (d : ℕ) (W : Finset V) : Finset (PossibleDFace V d) :=
  univ.filter (fun U => U.val ⊆ W)

/-- All internal read coordinates are disjoint from the pattern's prescribed
coordinates, provided W avoids all distinguished ridges. -/
theorem pentagon_induced_coords_disjoint (d : ℕ) (hv : Function.Injective v)
    (hC : ∀ i, v i ∉ C) (hCd : C.card+2 = d) (W : Finset V)
    (hW : ∀ i, ¬ pentagonRidge C v i ⊆ W) :
    Disjoint (pentagonPresentDFaces C v d hv hC hCd ∪ pentagonForbiddenDFaces C v d hCd)
      (inducedDFaceCoords d W) := by
  apply Finset.disjoint_left.mpr
  intro U hU hR
  have hsub : U.val ⊆ W := (mem_filter.mp hR).2
  rcases Finset.mem_union.mp hU with hP | hF
  · have hm : U.val ∈ pentagonPresent C v := by simpa [pentagonPresentDFaces] using hP
    obtain ⟨i,hi⟩ := (mem_pentagonPresent C v).mp hm
    have hs : pentagonRidge C v i ⊆ pentagonFacet C v i :=
      (pentagonRidge_subset_facet_iff hv hC i i).mpr (Or.inl rfl)
    exact hW i (hs.trans (hi.symm ▸ hsub))
  · have hm : U.val ∈ pentagonForbidden C v := by simpa [pentagonForbiddenDFaces] using hF
    obtain ⟨i,hi⟩ := (mem_pentagonForbidden.mp hm).2.1
    exact hW i (hi.trans hsub)

/-- Exact joint law of isolation and an arbitrary induced read event on a
clean vertex set. Conditional law is the original Bernoulli read law; the
product identity is valid even for zero-probability patterns. -/
theorem pentagon_induced_readProb_eq_mul (p : ℝ) (d : ℕ) (hv : Function.Injective v)
    (hC : ∀ i, v i ∉ C) (hCd : C.card+2 = d) (W : Finset V)
    (hW : ∀ i, ¬ pentagonRidge C v i ⊆ W) (E : Set (Finset (PossibleDFace V d))) :
    prescribedReadProb p (pentagonPresentDFaces C v d hv hC hCd)
      (pentagonForbiddenDFaces C v d hCd) (inducedDFaceCoords d W) E =
      (p^5 * (1-p)^(5*(Fintype.card V-d-2))) *
        prescribedReadProb p ∅ ∅ (inducedDFaceCoords d W) E := by
  rw [prescribedReadProb_eq_mul _ _ _ _ _ (pentagonDFaces_disjoint C v d hv hC hCd)
      (pentagon_induced_coords_disjoint C v d hv hC hCd W hW),
    pentagonIsolationProb_eq C v p d hv hC hCd]

end TopComb.RandomGraph
