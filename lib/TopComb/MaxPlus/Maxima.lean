module

public import TopComb.MaxPlus.Colorful
public import TopComb.MaxPlus.Label

/-! # Counting choices of max-plus Tverberg parts, arXiv:0804.1361, §6 -/

@[expose] public section
noncomputable section
namespace TopComb.MaxPlus
open Equiv Finset TropicalConvexity
open scoped Classical

variable {D J : Type} [Fintype D] [Fintype J] {r : ℕ}

/-- The hulls of the fibers of a coloring have a common point. -/
def Meets {q : ℕ} (x : J → D → WithBot ℝ) (c : J → Fin q) : Prop :=
  ∃ p, ∀ k, p ∈ tropicalConvexHull (x '' (c ⁻¹' {k}))

omit [Fintype J] in
private theorem group_max (x : J → D → WithBot ℝ) (e : Slot D r ≃ J)
    (l : Slot D r → WithBot ℝ) (p : D → WithBot ℝ)
    (hl : ∀ u i, l u + homogenize (x (e u)) i ≤ homogenize p i)
    (c : Slot D r → Fin (r+1))
    (h : ∀ i k, ∃ u, l u + homogenize (x (e u)) i = homogenize p i ∧ c u = k) :
    Meets x (c ∘ e.symm) := by
  refine ⟨p, fun k => ?_⟩
  let A := {u : Slot D r // c u = k}
  have hx : Set.range (fun u : A => x (e u)) ⊆ x '' ((c ∘ e.symm) ⁻¹' {k}) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨e u, by simp [u.property],rfl⟩
  apply tropicalConvexHull_mono hx
  refine hull_of_max _ (fun u : A => l u) p (fun u i => hl u i) (fun i => ?_)
  obtain ⟨u,hu,hc⟩ := h i k
  exact ⟨⟨u,hc⟩,hu⟩

/-- Every tuple of permutations yields a partition. Its labels on the fixed
columns and the permutations can be recovered from the partition. -/
theorem ordered [NeZero r] (x : J → D → WithBot ℝ)
    (hj : Fintype.card J = (Fintype.card D + 1) * r + 1) :
    ∃ e : Slot D r ≃ J, ∀ σ : D → Perm (Fin r), ∃ g, Meets x (label σ g ∘ e.symm) := by
  let A (it : Option D × Fin r) (j) := homogenize (x j) it.1
  obtain ⟨e,l,hl,h0,hm,hp⟩ := scale A (by simp [hj, Fintype.card_prod])
  let p (i : D) := l (some (some i,0)) + x (e (some (some i,0))) i
  let R (i : Option D) (u) := l u + homogenize (x (e u)) i = homogenize p i
  have hle (u i) : l u + homogenize (x (e u)) i ≤ homogenize p i := by
    cases i with
    | none => simpa using hl u
    | some i => exact hm (some i,0) u
  have he (i) (t : Fin r) : R i (some (i,t)) := by
    apply le_antisymm (hle _ _)
    cases i with
    | none => simpa [A, h0] using hm (none,t) none
    | some i => exact hm (some i,t) (some (some i,0))
  have ho (k) : ∃ f : Perm (Slot D r), f none = k ∧ ∀ it, R it.1 (f (some it)) := by
    obtain ⟨f,hf,hf'⟩ := hp k
    exact ⟨f,hf,fun it => (hf' it).trans (he it.1 it.2)⟩
  refine ⟨e, fun σ => ?_⟩
  obtain ⟨g,hg⟩ := exists_label R (by simp [R,h0]) he ho σ
  exact ⟨g,group_max x e l p hle _ hg⟩

end TopComb.MaxPlus
