module

public import TopComb.PlanarSierksma.Directions

/-! # Two partitions around a deep point

Lemma 3 of arXiv:2604.18485. The alternating triples give one partition.
The side of the oriented line from the first point to the fourth changes
under a shift by three. Consecutive chords exhibiting the change of side
give the second partition.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset

private theorem change_side (q : Fin 6 → ℂ) (z : ℂ)
    (h : ∀ a, area z (q a) (q (a+3)) ≠ 0) :
    ∃ d, 0 < area z (q (d+3)) (q d) ∧ 0 < area z (q (d+1)) (q (d+4)) := by
  let r := fun a => 0 < area z (q a) (q (a+3))
  have opposite (a : Fin 6) : 0 < area z (q (a+3)) (q a) ↔ ¬ r a := by
    rw [← rot,swap,rot]
    exact neg_pos.trans ⟨fun h' => h'.not_gt,fun h' => lt_of_le_of_ne (not_lt.mp h') (h _)⟩
  by_contra! hn
  have step (a : Fin 6) (ha : r (a+1)) : r a := by
    by_contra h'
    apply (hn a ((opposite _).mpr h')).not_gt
    rw [(show ∀ d : Fin 6, d+4 = d+1+3 by decide) a]
    exact ha
  have h₁ : r 0 → r 3 := fun h₀ => step 3 (step 4 (step 5 h₀))
  have h₂ : r 3 → r 0 := fun h₀ => step 0 (step 1 (step 2 h₀))
  have h₃ : r 3 ↔ ¬ r 0 := opposite 0
  tauto

private theorem triple {q : Fin 6 → ℂ} {z : ℂ} {a b c : Fin 6}
    (h₁ : 0 < area z (q a) (q b)) (h₂ : 0 < area z (q b) (q c))
    (h₃ : 0 < area z (q c) (q a)) : z ∈ block q {a,b,c} := by
  rw [← rot] at h₁ h₂ h₃
  exact interior_subset (triangle_strict (convex_convexHull _ _)
    (mem_block (i := a) (by simp)) (mem_block (i := b) (by simp))
    (mem_block (i := c) (by simp)) h₁ h₂ h₃)

private def alternating : Bool → Finset (Fin 6)
  | false => {0,2,4}
  | true => {0,2,3}

private theorem second {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ}
    {i : ι} (e : Fin 6 ↪ ι) (hne : ∀ a, i ≠ e a)
    (hall : ∀ j, i ≠ j → ∃ a, e a = j)
    (hs : ∀ a b, b = a+1 ∨ b = a+2 → 0 < area (p i) (p (e a)) (p (e b)))
    (h₁ : 0 < area (p i) (p (e 3)) (p (e 0)))
    (h₂ : 0 < area (p i) (p (e 1)) (p (e 4))) :
    2 ≤ (fiber p (p i)).ncard := by
  rw [show 2 = Fintype.card Bool by decide]
  refine from_six e hne hall alternating (by decide) ?_
  rintro (_|_)
  · rw [show (alternating false)ᶜ = {1,3,5} by decide]
    exact ⟨triple (hs 0 2 (by decide)) (hs 2 4 (by decide)) (hs 4 0 (by decide)),
      triple (hs 1 3 (by decide)) (hs 3 5 (by decide)) (hs 5 1 (by decide))⟩
  · rw [show (alternating true)ᶜ = {1,4,5} by decide]
    exact ⟨triple (hs 0 2 (by decide)) (hs 2 3 (by decide)) h₁,
      triple h₂ (hs 4 5 (by decide)) (hs 5 1 (by decide))⟩

/-- Lemma 3 of arXiv:2604.18485. An input point of depth three is
the unique intersection point of at least two distinct partitions. -/
theorem birch {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ}
    (hn : Fintype.card ι = 7) (hg : General p) {i : ι} (hz : p i ∈ core p) :
    2 ≤ (fiber p (p i)).ncard := by
  let Y := univ.erase i
  have hY : #Y = 6 := by simp [Y,hn]
  let u : Fin 6 ≃ Y := (finCongr hY.symm).trans Y.equivFin.symm
  let arg (a : Fin 6) := (p (u a) - p i).arg
  let σ := Tuple.sort arg
  let e : Fin 6 ↪ ι := ⟨fun a => ↑(u (σ a)),
    fun a b he => σ.injective (u.injective (Subtype.ext he))⟩
  have hne (a) : i ≠ e a := (mem_erase.mp (u (σ a)).property).1.symm
  have hall (j) (hj : i ≠ j) : ∃ a, e a = j := by
    refine ⟨σ.symm (u.symm ⟨j,mem_erase.mpr ⟨hj.symm,mem_univ _⟩⟩),?_⟩
    change (u (σ (σ.symm (u.symm ⟨j,mem_erase.mpr ⟨hj.symm,mem_univ _⟩⟩)))).val = j
    simp
  have h := next_left hg hz e hne hall (Tuple.monotone_sort arg)
  have h₀ : ∀ a : Fin 6, a ≠ a+3 := by decide
  obtain ⟨d,h₁,h₂⟩ := change_side (p ∘ e) (p i)
    (fun a => hg.2 (hne a) (hne _) (e.injective.ne (h₀ a)))
  let e' := (Equiv.addLeft d).toEmbedding.trans e
  refine second e' (fun a => hne _) ?_ ?_ ?_ h₂
  · intro j hj
    obtain ⟨a,rfl⟩ := hall j hj
    exact ⟨(Equiv.addLeft d).symm a,by simp [e']⟩
  · intro a b hb
    apply h (d+a) (d+b)
    rcases hb with rfl | rfl
    · exact .inl (add_assoc _ _ _).symm
    exact .inr (add_assoc _ _ _).symm
  · change 0 < area (p i) (p (e (d+3))) (p (e (d+0)))
    rw [add_zero]
    exact h₁

end TopComb.PlanarSierksma
