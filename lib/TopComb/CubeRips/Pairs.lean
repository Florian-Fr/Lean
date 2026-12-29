module

public import TopComb.CubeRips.Cluster

/-! # Pairwise intersecting pairs

For the links of arXiv:2103.01040. A pairwise intersecting family of
two-element sets is contained in a star, or consists of the three
edges of a triangle. The vertices of the latter are listed in decreasing
order for counting.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset TauCeti.SetLike

variable {V : Type} {σ : Finset V} {L : V → Finset ℕ}

/-- An edge in the collection of labels. -/
def Edge (L : V → Finset ℕ) (σ : Finset V) (a b : ℕ) :=
  ∃ x ∈ σ, L x = {a,b}

theorem Edge.rev {a b} (h : Edge L σ a b) : Edge L σ b a := by
  simpa only [Edge,pair_comm b a] using h

theorem triangle_of_pairs (hn : σ.Nonempty) (hp : ∀ x ∈ σ, #(L x) = 2)
    (hI : ∀ x ∈ σ, ∀ y ∈ σ, ∃ i ∈ L x, i ∈ L y)
    (hE : ∀ i, ∃ x ∈ σ, i ∉ L x) :
    ∃ a b c : ℕ, c < b ∧ b < a ∧ Edge L σ a b ∧ Edge L σ a c ∧ Edge L σ b c := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨a,b,hab,hx'⟩ := card_eq_two.mp (hp x hx)
  obtain ⟨y,hy,ha⟩ := hE a
  obtain ⟨z,hz,hb⟩ := hE b
  have by' : b ∈ L y := by
    obtain ⟨i,hi,hi'⟩ := hI x hx y hy
    rw [hx',mem_insert,mem_singleton] at hi
    grind
  have az : a ∈ L z := by
    obtain ⟨i,hi,hi'⟩ := hI x hx z hz
    rw [hx',mem_insert,mem_singleton] at hi
    grind
  obtain ⟨c,cy,cz⟩ := hI y hy z hz
  have hac : a ≠ c := fun h => ha (h.symm ▸ cy)
  have hbc : b ≠ c := fun h => hb (h.symm ▸ cz)
  have ab : Edge L σ a b := ⟨x,hx,hx'⟩
  have ac : Edge L σ a c :=
    ⟨z,hz,(eq_of_subset_of_card_le
      (show ({a,c} : Finset ℕ) ⊆ L z by
        exact insert_subset az (singleton_subset_iff.mpr cz))
      (by simp [hp z hz,hac])).symm⟩
  have bc : Edge L σ b c :=
    ⟨y,hy,(eq_of_subset_of_card_le
      (show ({b,c} : Finset ℕ) ⊆ L y by
        exact insert_subset by' (singleton_subset_iff.mpr cy))
      (by simp [hp y hy,hbc])).symm⟩
  rcases lt_or_gt_of_ne hab with h|h
  · rcases lt_or_gt_of_ne hac with h'|h'
    · rcases lt_or_gt_of_ne hbc with h''|h''
      · exact ⟨c,b,a,h,h'',bc.rev,ac.rev,ab.rev⟩
      · exact ⟨b,c,a,h',h'',bc,ab.rev,ac.rev⟩
    · exact ⟨b,a,c,h',h,ab.rev,bc,ac⟩
  · rcases lt_or_gt_of_ne hbc with h'|h'
    · rcases lt_or_gt_of_ne hac with h''|h''
      · exact ⟨c,a,b,h,h'',ac.rev,bc.rev,ab⟩
      · exact ⟨a,c,b,h',h'',ac,ab,bc.rev⟩
    · exact ⟨a,b,c,h',h,ab,ac,bc⟩

theorem subset_triangle {a b c : ℕ} (h₁ : c < b) (h₂ : b < a)
    {s : Finset ℕ} (hs : #s = 2)
    (hab : ∃ i ∈ s, i ∈ ({a,b} : Finset ℕ)) (hac : ∃ i ∈ s, i ∈ ({a,c} : Finset ℕ))
    (hbc : ∃ i ∈ s, i ∈ ({b,c} : Finset ℕ)) :
    s = {a,b} ∨ s = {a,c} ∨ s = {b,c} := by
  have eq {i j : ℕ} (h : j < i) (hi : i ∈ s) (hj : j ∈ s) : s = {i,j} :=
    (eq_of_subset_of_card_le
      (show ({i,j} : Finset ℕ) ⊆ s by
        exact insert_subset hi (singleton_subset_iff.mpr hj))
      (by simp [hs,h.ne'])).symm
  simp only [mem_insert,mem_singleton] at hab hac hbc
  have ab := @eq _ _ h₂
  have ac := @eq _ _ (h₁.trans h₂)
  have bc := @eq _ _ h₁
  grind

/-- Decreasing triples of positions, excluding the leading bit. -/
def triples (s : Finset ℕ) (t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((s ×ˢ s) ×ˢ range t |>.filter fun e =>
    e.1.1 < t ∧ e.1.2 < e.1.1 ∧ e.2 < e.1.2).image fun e => (e.1.1,e.1.2,e.2)

theorem mem_triples {s : Finset ℕ} {t a b c : ℕ} :
    (a,b,c) ∈ triples s t ↔ a ∈ s ∧ b ∈ s ∧ a < t ∧ b < a ∧ c < b := by
  simp [triples]
  grind

theorem card_triples (s : Finset ℕ) (t : ℕ) :
    #(triples s t) = ∑ a ∈ s with a < t, ∑ b ∈ s with b < a, b := by
  let T (a : ℕ) := (s.filter (· < a)).biUnion fun b =>
    (range b).image fun c => (a,b,c)
  have m (a : ℕ) (u : ℕ × ℕ × ℕ) :
      u ∈ T a ↔ u.1 = a ∧ u.2.1 ∈ s ∧ u.2.1 < a ∧ u.2.2 < u.2.1 := by
    rcases u with ⟨i,j,k⟩
    simp [T]
    grind
  have eq : triples s t = (s.filter (· < t)).biUnion T := by
    ext ⟨a,b,c⟩
    rw [mem_triples,mem_biUnion]
    simp only [m,mem_filter]
    grind
  rw [eq,card_biUnion]
  · refine sum_congr rfl fun a _ => ?_
    unfold T
    rw [card_biUnion]
    · exact sum_congr rfl fun b _ =>
        (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)).trans
          (card_range _)
    intro b _ c _ h
    simp [disjoint_left,h.symm]
  intro a _ b _ h
  exact disjoint_left.mpr fun u hu hv => h (((m a u).mp hu).1.symm.trans ((m b u).mp hv).1)

end TopComb.CubeRips
