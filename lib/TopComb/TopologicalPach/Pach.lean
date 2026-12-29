module

public import TopComb.TopologicalPach.Box
public import TopComb.TopologicalPach.Expansion
public import TopComb.CohenMacaulay.Basic

/-! # The topological Pach number of the join of discrete sets, arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Expansion TauCeti TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

/-- The vertices in the `d+1` parts, each of size `n`. -/
abbrev Vert (d n : ℕ) := Fin (d+1) × Fin n

/-- The join of the discrete parts. -/
def complex (d n : ℕ) : AbstractSimplicialComplex (Vert d n) where
  faces := {s | s.Nonempty ∧ s ∈ multipartite (Fin (d+1)) (Fin n)}
  isRelLowerSet_faces := fun _ h =>
    ⟨h.1, fun _ hsub he => ⟨he, multipartite_down _ h.2 _ hsub⟩⟩
  singleton_mem v := ⟨singleton_nonempty _, by simp [multipartite]⟩

variable {d n m : ℕ}

/-- A maximal simplex is indexed by one vertex from each part. -/
def transversal (a : Fin (d+1) → Fin n) : Finset (Vert d n) :=
  univ.image fun i => (i, a i)

@[simp] theorem mem_transversal {a : Fin (d+1) → Fin n} {v : Vert d n} :
    v ∈ transversal a ↔ a v.1 = v.2 := by
  rcases v with ⟨i, z⟩
  simp [transversal]

theorem transversal_injective :
    Function.Injective (transversal (d := d) (n := n)) := by
  intro a b he
  funext i
  have h : (i, a i) ∈ transversal b := he ▸ (by simp : (i, a i) ∈ transversal a)
  exact (mem_transversal.mp h).symm

@[simp] theorem card_transversal (a : Fin (d+1) → Fin n) :
    #(transversal a) = d+1 := by
  rw [transversal, card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
  simp

theorem transversal_mem (a : Fin (d+1) → Fin n) :
    transversal a ∈ complex d n := by
  refine ⟨card_pos.mp (by simp), fun i hi j hj he => ?_⟩
  exact Prod.ext he ((mem_transversal.mp hi).symm.trans
    ((congrArg a he).trans (mem_transversal.mp hj)))

theorem extends_to_transversal [NeZero n] {s : Finset (Vert d n)}
    (hs : s ∈ complex d n) : ∃ a, s ⊆ transversal a := by
  classical
  have hx (i : Fin (d+1)) : ∃ j, ∀ v ∈ s, v.1 = i → j = v.2 := by
    by_cases h : ∃ v ∈ s, v.1 = i
    · obtain ⟨v, hv, rfl⟩ := h
      exact ⟨v.2, fun w hw he => congrArg Prod.snd (hs.2 hv hw he.symm)⟩
    push Not at h
    exact ⟨0, fun v hv he => (h v hv he).elim⟩
  choose a ha using hx
  exact ⟨a, fun v hv => mem_transversal.mpr (ha _ v hv rfl)⟩

theorem pure [NeZero n] : (complex d n).toPreAbstractSimplicialComplex.IsPure d := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun s hs => ?_
  obtain ⟨a, ha⟩ := extends_to_transversal hs
  exact ⟨_, transversal_mem a, ha, card_transversal a⟩

theorem aug_eq (d n : ℕ) : augFaces (complex d n).toPreAbstractSimplicialComplex =
    multipartite (Fin (d+1)) (Fin n) := by
  ext s
  change (s = ∅ ∨ s.Nonempty ∧ _) ↔ _
  rcases s.eq_empty_or_nonempty with rfl|h
  · simp [multipartite]
  · simp [h, h.ne_empty]

open scoped Classical in
/-- The transversals whose closed simplices have image containing `p`. -/
def hit (f : (complex d n).Realization → Fin d → ℝ) (p : Fin d → ℝ) :=
  univ.filter fun a : Fin (d+1) → Fin n =>
    ∃ x, x.val.support ⊆ transversal a ∧ f x = p

/-- A common image point for all the transversals of equal-sized subfamilies. -/
def Guaranteed (d n s : ℕ) : Prop :=
  ∀ f : (complex d n).Realization → Fin d → ℝ, Continuous f → ∃ p, HasBox (hit f p) s

/-- The largest side length guaranteed for every continuous map. -/
def number (d n : ℕ) : ℕ := sSup {s | Guaranteed d n s}

theorem Guaranteed.le (h : Guaranteed d n m) : m ≤ n := by
  obtain ⟨_, _, hv, _⟩ := h (fun _ => 0) continuous_const
  simpa using Fintype.card_le_of_injective _ (hv 0)

theorem Guaranteed.le_number (h : Guaranteed d n m) : m ≤ number d n :=
  le_csSup (s := {s | Guaranteed d n s}) ⟨n, fun _ h => Guaranteed.le h⟩ h

theorem guaranteed_one [NeZero n] (d : ℕ) : Guaranteed d n 1 := by
  classical
  intro f _
  let x := vertex (complex d n) (0, 0)
  refine ⟨f x, fun _ _ => 0, fun _ => Function.injective_of_subsingleton _,
    mem_boxArrays.mpr fun _ => mem_filter.mpr ⟨mem_univ _, x, ?_, rfl⟩⟩
  simp [x, support_vertex]

theorem guaranteed_number [NeZero n] (d : ℕ) : Guaranteed d n (number d n) :=
  Nat.sSup_mem (s := {s | Guaranteed d n s}) ⟨1, guaranteed_one d⟩
    ⟨n, fun _ h => Guaranteed.le h⟩

end TopComb.TopologicalPach
