module

public import NeuralCodes.ColumnTest
public import NeuralCodes.DigitLoop
public import NeuralCodes.SeenWalk

/-!
# Four column indices in a common simplex

The test of membership in a variable complex ranges over the faces of the fixed
six-vertex complex. The same test of inclusion applies to the triangles of the disks.
-/

@[expose] public section

namespace NeuralCodes.Cook

open SAT PreAbstractSimplicialComplex Finset

variable {X : Type} {C : Ctx X} {q : X → Finset ℕ}

/-- Four indices drawn from the column range. Repetitions are allowed. -/
def Four (C : Ctx X) (q : X → Finset ℕ) : Prop :=
  ∃ a b c d : X → ℕ, Index C width 2 a ∧ Index C width 2 b ∧ Index C width 2 c ∧
    Index C width 2 d ∧ ∀ x, q x = {a x, b x, c x, d x}

/-- Recognize the indices belonging to a family of sets of columns. -/
def Recognized (C : Ctx X) (f : X → Finset ℕ) : Prop :=
  ∀ z, Index C width 2 z → Test C (fun x => z x ∈ f x)

theorem Four.subset (hq : Four C q) {f : X → Finset ℕ} (hf : Recognized C f) :
    Test C (fun x => q x ⊆ f x) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, he⟩ := hq
  apply ((hf a ha).conj ((hf b hb).conj ((hf c hc).conj (hf d hd)))).congr
  intro x
  simp only [he, insert_subset_iff, singleton_subset_iff]

theorem Four.triangle (hq : Four C q) {a b c : X → ℕ}
    (ha : Seen C a) (hb : Seen C b) (hc : Seen C c) :
    Test C (fun x => q x ⊆ {a x, b x, c x}) := by
  apply hq.subset
  intro z hz
  exact ((ha z hz).disj ((hb z hz).disj (hc z hz))).congr fun _ => by simp

/-- Some face contains all the selected columns. -/
def Covered {s : ℕ} (K : PreAbstractSimplicialComplex (Vertex s s)) (Q : Finset ℕ) : Prop :=
  ∃ σ ∈ K, Q ⊆ σ.image column

theorem Four.push (hq : Four C q) :
    Four (Cook.push C) (fun x => q x.1) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, he⟩ := hq
  exact ⟨_, _, _, _, ha.lift (pushExt C), hb.lift (pushExt C), hc.lift (pushExt C),
    hd.lift (pushExt C), fun y => he y.1⟩

/-- An index lies in the image of a fixed set of labels when one of its labels
has that column. -/
private theorem recognized_image {V : Type} [Finite V] {f : X → V → ℕ}
    (hf : ∀ v, Seen C (fun x => f x v)) (s : Finset V) :
    Recognized C (fun x => s.image (f x)) := by
  intro z hz
  refine (Test.existsFinite (P := fun x v => v ∈ s ∧ z x = f x v)
    (fun v => (Test.const _).conj (hf v z hz))).congr ?_
  intro x
  simp only [Finset.mem_image, eq_comm]

/-- Test all faces of the join of the two subdivided intervals. -/
theorem Four.variable_test (hq : Four C q) {i : (x : X) → Pos (C.word x)} (hi : At C i) :
    Test C (fun x => Covered (bBall ((C.word x).length + 1) (i x)) (q x)) := by
  let f := fun x r => column (emb ((C.word x).length + 1) (i x) r)
  refine (Test.existsFinite (P := fun x σ => σ ∈ ball ∧ q x ⊆ σ.image (f x))
    (fun σ => (Test.const _).conj
      (hq.subset (recognized_image (f := f) hi.seen_emb σ)))).congr ?_
  intro x
  constructor
  · rintro ⟨σ, hs, h⟩
    refine ⟨_, mem_map_iff.mpr ⟨σ, hs, rfl⟩, ?_⟩
    rwa [image_image]
  rintro ⟨τ, ht, h⟩
  obtain ⟨σ, hs, rfl⟩ := mem_map_iff.mp ht
  exact ⟨σ, hs, by rwa [image_image] at h⟩

end NeuralCodes.Cook
