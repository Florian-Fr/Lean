module

public import TopComb.MaxPlus.Scaling

/-! # Max-plus colorful Carathéodory, Theorems 7 and 8 of arXiv:0804.1361 -/

@[expose] public section
noncomputable section
namespace TopComb.MaxPlus
open TropicalConvexity Finset

variable {D I : Type}

/-- Max-plus convex sets contain the max-plus convex hull of their points. -/
def IsConvex (S : Set (D → WithBot ℝ)) : Prop := tropicalConvexHull S ⊆ S

/-- A homogeneous combination having the correct maximum in every coordinate. -/
theorem hull_of_max [Fintype I] (x : I → D → WithBot ℝ) (c : I → WithBot ℝ)
    (p : D → WithBot ℝ) (hle : ∀ i k, c i + homogenize (x i) k ≤ homogenize p k)
    (he : ∀ k, ∃ i, c i + homogenize (x i) k = homogenize p k) :
    p ∈ tropicalConvexHull (Set.range x) := by
  have h (k) : univ.sup (fun i => c i + homogenize (x i) k) = homogenize p k := by
    refine le_antisymm (Finset.sup_le fun i _ => hle i k) ?_
    obtain ⟨i, hi⟩ := he k
    exact hi.ge.trans (Finset.le_sup (f := fun j => c j + homogenize (x j) k) (mem_univ i))
  exact (mem_tropicalConvexHull_range_iff x).mpr
    ⟨c, by simpa using h none, fun k => (h (some k)).symm⟩

/-- A term of a max-plus combination attaining a prescribed coordinate. -/
theorem term {S : Set (D → WithBot ℝ)} {p : D → WithBot ℝ} (h : p ∈ tropicalConvexHull S)
    (i : Option D) :
    ∃ (v : D → WithBot ℝ) (l : WithBot ℝ), v ∈ S ∧
      (∀ k, l + homogenize v k ≤ homogenize p k) ∧ l + homogenize v i = homogenize p i := by
  classical
  obtain ⟨s,c,hs,hc,hp⟩ := h
  have hn : s.Nonempty := by
    by_contra! he
    simp [he] at hc
  have hu (k) : s.sup (fun v => c v + homogenize v k) = homogenize p k := by
    cases k with
    | none => simpa using hc
    | some k => exact (hp k).symm
  obtain ⟨v,hv,he⟩ := exists_mem_eq_sup s hn (fun v => c v + homogenize v i)
  refine ⟨v, c v, hs hv, fun k => ?_, he.symm.trans (hu i)⟩
  exact (Finset.le_sup (f := fun v => c v + homogenize v k) hv).trans_eq (hu k)

variable [Fintype D]

private theorem select {X : Option D → Set (D → WithBot ℝ)}
    {b : Option D → D → WithBot ℝ} {p : D → WithBot ℝ}
    (hb : ∀ i, b i ∈ tropicalConvexHull (X i)) {c : Option D → WithBot ℝ}
    (hle : ∀ i k, c i + homogenize (b i) k ≤ homogenize p k)
    (he : ∀ i, c i + homogenize (b i) i = homogenize p i) :
    ∃ x, (∀ i, x i ∈ X i) ∧ p ∈ tropicalConvexHull (Set.range x) := by
  choose x l hx hu hm using fun i => term (hb i) i
  refine ⟨x, hx, hull_of_max x (fun i => c i + l i) p (fun i k => ?_) (fun i => ⟨i, ?_⟩)⟩
  · rw [add_assoc]
    exact (add_le_add_right (hu i k) _).trans (hle i k)
  · rw [add_assoc, hm, he]

/-- **Theorem 7** of arXiv:0804.1361. The additional index `none` records
a term with coefficient zero. -/
theorem colorful (X : Option D → Set (D → WithBot ℝ)) (p : D → WithBot ℝ)
    (h : ∀ i, p ∈ tropicalConvexHull (X i)) :
    ∃ x, (∀ i, x i ∈ X i) ∧ p ∈ tropicalConvexHull (Set.range x) :=
  select (b := fun _ => p) (c := fun _ => 0) h (by simp) (by simp)

/-- **Theorem 8** of arXiv:0804.1361. The point may vary over a max-plus convex set. -/
theorem colorful_set (X : Option D → Set (D → WithBot ℝ)) {C : Set (D → WithBot ℝ)}
    (hc : IsConvex C) (h : ∀ i, ∃ p ∈ C, p ∈ tropicalConvexHull (X i)) :
    ∃ x, (∀ i, x i ∈ X i) ∧ ∃ p ∈ C, p ∈ tropicalConvexHull (Set.range x) := by
  classical
  choose b hb hX using h
  obtain ⟨σ,c,hc',hmax⟩ := square (fun i j => homogenize (b j) i)
  let p (k : D) := univ.sup fun j => c j + b (σ j) k
  have he (k) : c k + homogenize (b (σ k)) k = homogenize p k := by
    have hsup : (univ.sup fun j => c j + homogenize (b (σ j)) k) = homogenize p k := by
      cases k with
      | none => simpa using hc'
      | some k => rfl
    exact le_antisymm ((Finset.le_sup (f := fun j => c j + homogenize (b (σ j)) k)
      (mem_univ k)).trans_eq hsup) (hsup.ge.trans (Finset.sup_le fun j _ => hmax k j))
  have hle (j k) := (hmax k j).trans_eq (he k)
  have hp := hc (tropicalConvexHull_mono (Set.range_subset_iff.mpr (fun i => hb (σ i)))
    (hull_of_max (b ∘ σ) c p hle (fun k => ⟨k,he k⟩)))
  obtain ⟨x,hx,hxp⟩ := select (X := X ∘ σ) (b := b ∘ σ) (c := c)
    (fun i => hX (σ i)) hle he
  refine ⟨x ∘ σ.symm, fun i => ?_, p, hp, tropicalConvexHull_mono ?_ hxp⟩
  · simpa using hx (σ.symm i)
  · rintro _ ⟨i,rfl⟩
    exact ⟨σ i, by simp⟩

end TopComb.MaxPlus
