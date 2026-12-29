module

public import TopComb.PlanarSierksma.Edges
public import TopComb.Convex.TverbergPartitions

/-! # Partitions with a prescribed common point in arXiv:2604.18485

An unordered partition with a unique point of intersection can be counted
at that point. Distinct points give disjoint sets of partitions.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset

variable {ι : Type*} {p : ι → ℂ} {a b z : ℂ}

/-- Convex hull indexed by a set of labels. -/
def block (p : ι → ℂ) (A : Finset ι) := convexHull ℝ (p '' (A : Set ι))

theorem mem_block {i : ι} {A : Finset ι} (hi : i ∈ A) : p i ∈ block p A :=
  subset_convexHull ℝ _ ⟨_,hi,rfl⟩

theorem block_nonempty {A : Finset ι} (hz : z ∈ block p A) : A ≠ ∅ := by
  rintro rfl
  simp [block] at hz

@[simp] theorem block_one (p : ι → ℂ) (i : ι) : block p {i} = {p i} := by simp [block]

variable [Fintype ι] [DecidableEq ι]

/-- Three parts with a unique common point. -/
def fiber (p : ι → ℂ) (z : ℂ) : Set (Finpartition (univ : Finset ι)) :=
  {P | #P.parts = 3 ∧ (⋂ A ∈ P.parts, block p A) = {z}}

theorem included : fiber p z ⊆ tverbergPartitions p 3 := by
  intro P hP
  exact ⟨hP.1,show (⋂ A ∈ P.parts, block p A).Nonempty from
    hP.2.symm ▸ Set.singleton_nonempty _⟩

theorem unique_point {P : Finpartition (univ : Finset ι)}
    (ha : P ∈ fiber p a) (hb : P ∈ fiber p b) : a = b :=
  Set.singleton_injective (ha.2.symm.trans hb.2)

/-- Three nonempty disjoint parts with singleton intersection give an
unordered Tverberg partition. -/
theorem partition {A B C : Finset ι} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hu : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C)
    (ha : z ∈ block p A) (hb : z ∈ block p B) (hc : z ∈ block p C)
    (he : ∀ x, x ∈ block p A → x ∈ block p B → x = z) :
    ∃ P ∈ fiber p z, P.parts = {A,B,C} := by
  have na := block_nonempty ha
  have nb := block_nonempty hb
  have nc := block_nonempty hc
  have nab : A ≠ B := fun e => na (disjoint_self.mp (e.symm ▸ hAB))
  have nac : A ≠ C := fun e => na (disjoint_self.mp (e.symm ▸ hAC))
  have nbc : B ≠ C := fun e => nb (disjoint_self.mp (e.symm ▸ hBC))
  refine ⟨Finpartition.ofExistsUnique {A,B,C} (fun _ _ => subset_univ _) ?_ ?_,
    ⟨card_triple_eq_three_iff.mpr ⟨nab,nac,nbc⟩,?_⟩,rfl⟩
  · intro i _
    have hab : i ∈ A → i ∉ B := fun h => disjoint_left.mp hAB h
    have hac : i ∈ A → i ∉ C := fun h => disjoint_left.mp hAC h
    have hbc : i ∈ B → i ∉ C := fun h => disjoint_left.mp hBC h
    rcases hu i with h|h|h
    · exact ⟨A,by simp [h],by simp only [mem_insert, mem_singleton]; grind⟩
    · exact ⟨B,by simp [h],by simp only [mem_insert, mem_singleton]; grind⟩
    · exact ⟨C,by simp [h],by simp only [mem_insert, mem_singleton]; grind⟩
  · simp [Ne.symm na,Ne.symm nb,Ne.symm nc]
  · change (⋂ s ∈ ({A,B,C} : Finset (Finset ι)), block p s) = _
    ext x
    simp only [mem_insert,mem_singleton,Set.mem_iInter,Set.mem_singleton_iff]
    constructor
    · intro hx
      exact he x (hx _ (.inl rfl)) (hx _ (.inr (.inl rfl)))
    · rintro rfl s (rfl|rfl|rfl) <;> assumption


/-- The construction with a singleton and two triples. -/
theorem triples {i : ι} {A B : Finset ι} (ha : i ∉ A) (hb : i ∉ B)
    (hd : Disjoint A B) (hu : ∀ j, i ≠ j → j ∈ A ∨ j ∈ B)
    (h₁ : p i ∈ block p A) (h₂ : p i ∈ block p B) :
    ∃ P ∈ fiber p (p i), P.parts = {{i},A,B} :=
  partition (by simpa) (by simpa) hd (fun j => by
    by_cases he : i = j
    · exact .inl (by simp [he])
    · exact .inr (hu j he)) (by simp) h₁ h₂ (by simp)

variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L]

/-- The two triples are recorded by one of them. Its complement represents
the same unordered partition. -/
theorem from_six {i : ι} (e : J ↪ ι) (hne : ∀ a, i ≠ e a)
    (hall : ∀ j, i ≠ j → ∃ a, e a = j) (A : L → Finset J)
    (hd : ∀ x y, A x = A y ∨ A x = (A y)ᶜ → x = y)
    (h : ∀ x, p i ∈ block (p ∘ e) (A x) ∧ p i ∈ block (p ∘ e) (A x)ᶜ) :
    Fintype.card L ≤ (fiber p (p i)).ncard := by
  have eq (s : Finset J) : block p (s.map e) = block (p ∘ e) s := by
    rw [block,block,coe_map,Set.image_image]
    rfl
  have hi (s : Finset J) : i ∉ s.map e := by
    intro hn
    obtain ⟨a,_,ha⟩ := mem_map.mp hn
    exact hne a ha.symm
  have H (x : L) : ∃ P ∈ fiber p (p i), P.parts = {{i},(A x).map e,((A x)ᶜ).map e} := by
    refine triples (hi _) (hi _) ?_ ?_ ((eq _).symm ▸ (h x).1) ((eq _).symm ▸ (h x).2)
    · simp
      exact disjoint_compl_right
    · intro j hj
      obtain ⟨a,rfl⟩ := hall j hj
      by_cases ha : a ∈ A x
      · exact .inl (mem_map.mpr ⟨a,ha,rfl⟩)
      exact .inr (mem_map.mpr ⟨a,mem_compl.mpr ha,rfl⟩)
  choose P hP hparts using H
  have hinj : Function.Injective P := by
    intro x y he
    have hm : (A x).map e ∈ (P y).parts := by rw [← he,hparts]; simp
    rw [hparts] at hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with h₁|h₂|h₃
    · exact (hi (A x) (h₁.symm ▸ mem_singleton_self i)).elim
    · exact hd x y (.inl (map_injective e h₂))
    · exact hd x y (.inr (map_injective e h₃))
  simpa using Set.ncard_le_ncard_of_injOn (s := Set.univ) P (fun i _ => hP i) hinj.injOn

end TopComb.PlanarSierksma
