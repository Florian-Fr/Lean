module

public import TopComb.TopologicalPach.Pach

/-! # Pach families for arbitrary target spaces

This version uses the same colorful join and complete-box predicate as the Euclidean
topological Pach theorem, with no restriction on the target space.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset TopComb TauCeti AbstractSimplicialComplex

variable {d n s : ℕ} {M : Type*}

open scoped Classical in
/-- The transversals whose closed simplices map over the chosen point. -/
def hitIn (f : (complex d n).Realization → M) (p : M) :
    Finset (Fin (d+1) → Fin n) :=
  univ.filter (fun a => ∃ x, x.val.support ⊆ transversal a ∧ f x = p)

@[simp] theorem mem_hitIn (f : (complex d n).Realization → M) (p : M)
    (a : Fin (d+1) → Fin n) :
    a ∈ hitIn f p ↔ ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  simp [hitIn]

/-- A box in a subfamily is a box in the larger family. -/
theorem HasBox.mono {A B : Finset (Fin (d+1) → Fin n)} (h : A ⊆ B)
    (hA : HasBox A s) : HasBox B s := by
  obtain ⟨v, hv, hv'⟩ := hA
  exact ⟨v, hv, mem_boxArrays.mpr (fun g => h (mem_boxArrays.mp hv' g))⟩

/-- A box in the hitting family is a Pach family with s vertices in each part, in the
original complex, not in a subdivision. -/
theorem exists_PachFamily_of_hasBox_hitIn {f : (complex d n).Realization → M} {p : M}
    (h : HasBox (hitIn f p) s) :
    ∃ P : Fin (d+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
      ∀ a : Fin (d+1) → Fin n, (∀ i, a i ∈ P i) →
        ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  obtain ⟨v, hv, hv'⟩ := h
  refine ⟨fun i => univ.image (v i), fun i => by
    rw [card_image_of_injective _ (hv i), card_univ, Fintype.card_fin], ?_⟩
  intro a ha
  have he (i : Fin (d+1)) : ∃ j, v i j = a i := by
    obtain ⟨j, _, hj⟩ := mem_image.mp (ha i)
    exact ⟨j, hj⟩
  choose g hg using he
  have hm := mem_boxArrays.mp hv' g
  rw [show (fun i => v i (g i)) = a from funext hg] at hm
  exact (mem_hitIn f p a).mp hm

/-- A box of side one exists at some image point, for nonempty parts. -/
theorem exists_hitIn_hasBox_one [NeZero n] (f : (complex d n).Realization → M) :
    ∃ p, HasBox (hitIn f p) 1 := by
  classical
  let x := vertex (complex d n) (0, 0)
  refine ⟨f x, fun _ _ => 0, fun _ => Function.injective_of_subsingleton _,
    mem_boxArrays.mpr (fun _ => (mem_hitIn f (f x) _).2 ⟨x, ?_, rfl⟩)⟩
  simp [x, support_vertex]

end TopComb.TopologicalPach
