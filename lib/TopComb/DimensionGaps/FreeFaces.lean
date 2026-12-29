module

public import TopComb.DimensionGaps.ProjectivePlane
public import TopComb.Leray.JoinNumber
public import TopComb.Leray.CollapsibilityNumber
public import Mathlib.Data.Fintype.Sum

/-!
# Lower bounds for collapsibility under joins

In the notation of §4 of arXiv:0803.3520, a lower bound on the size of a free face
is a lower bound on `γ₀`, and hence also on `γ`. These bounds add under joins.
-/

@[expose] public section
noncomputable section
namespace TopComb.Leray.DimensionGaps

open Finset

variable {α β : Type*} {X : Set (Finset α)} {Y : Set (Finset β)} {k l : ℕ}

/-- A face contained in a unique facet must have at least `k` vertices. -/
def FreeFaceBound (X : Set (Finset α)) (k : ℕ) : Prop :=
  ∀ s t, s ⊆ t → t ∈ X → (∀ u ∈ X, s ⊆ u → u ⊆ t) → k ≤ #s

theorem FreeFaceBound.le (h : FreeFaceBound X k) (hx : X.Nonempty) :
    k ≤ collapsibilityNumber X := by
  refine le_iInf₂ fun d hd => Nat.cast_le.mpr ?_
  rcases Relation.ReflTransGen.cases_head hd with he|⟨_, ⟨s, t, hs, ht, hc, hf, _⟩, _⟩
  · exact False.elim (hx.ne_empty he)
  exact (h s t hs ht hf).trans hc

/-- Every edge of the six-vertex triangulation lies in two distinct triangles. -/
theorem plane_bound : FreeFaceBound plane 3 := by
  have pair : ∀ i, ∀ v ∈ triangle i,
      ∃ j, (triangle i).erase v ⊆ triangle j ∧ ¬ triangle j ⊆ triangle i := by decide
  intro s t hs ht hf
  obtain ⟨i, hi⟩ := ht
  have hsi := hs.trans hi
  by_contra! h
  obtain ⟨v, hv, hv'⟩ := (ssubset_iff_of_subset hsi).mp
    ⟨hsi, fun h' => (h.trans_eq (card_triangle i).symm).not_ge (card_le_card h')⟩
  obtain ⟨j, hj, hn⟩ := pair i v hv
  exact hn ((hf _ ⟨j, Subset.rfl⟩ ((subset_erase.mpr ⟨hsi, hv'⟩).trans hj)).trans hi)

variable [LinearOrder α] [LinearOrder β]

private def pair (s : Finset α) (t : Finset β) : Finset (α ⊕ₗ β) :=
  s.image inlLex ∪ t.image inrLex

private theorem pair_card (s : Finset α) (t : Finset β) : #(pair s t) = #s + #t := by
  have h : Disjoint (s.image (inlLex : α → α ⊕ₗ β)) (t.image inrLex) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, he⟩ := mem_image.mp hy
    exact inlLex_ne_inrLex a b he.symm
  rw [pair, card_union_of_disjoint h, card_image_of_injective _ inlLex_injective,
    card_image_of_injective _ inrLex_injective]

private theorem pair_subset {a c : Finset α} {b d : Finset β} :
    pair a b ⊆ pair c d ↔ a ⊆ c ∧ b ⊆ d := by
  refine ⟨fun h => ⟨fun x hx => ?_, fun y hy => ?_⟩,
    fun h => union_subset_union (image_mono _ h.1) (image_mono _ h.2)⟩
  · have he := h (mem_union_left _ (mem_image_of_mem inlLex hx))
    simpa [pair, inlLex_injective.eq_iff, (inlLex_ne_inrLex x _).symm] using he
  · have he := h (mem_union_right _ (mem_image_of_mem inrLex hy))
    simpa [pair, inrLex_injective.eq_iff, inlLex_ne_inrLex] using he

/-- The lower bound direction of Lemma 4.2 of arXiv:0803.3520. -/
theorem FreeFaceBound.add (hx : IsLowerSet X) (hy : IsLowerSet Y)
    (h : FreeFaceBound X k) (g : FreeFaceBound Y l) : FreeFaceBound (join X Y) (k+l) := by
  rintro s t hst ⟨c, hc, d, hd, rfl⟩ hf
  obtain ⟨a, ha, b, hb, rfl⟩ := isLowerSet_join hx hy hst
    (show pair c d ∈ join X Y from ⟨c, hc, d, hd, rfl⟩)
  obtain ⟨hac, hbd⟩ := pair_subset.mp hst
  change k + l ≤ #(pair a b)
  rw [pair_card]
  refine Nat.add_le_add (h a c hac hc ?_) (g b d hbd hd ?_)
  · intro u hu h₁
    exact (pair_subset.mp (hf _ ⟨u, hu, b, hb, rfl⟩
      (pair_subset.mpr ⟨h₁, Subset.rfl⟩))).1
  · intro u hu h₁
    exact (pair_subset.mp (hf _ ⟨a, ha, u, hu, rfl⟩
      (pair_subset.mpr ⟨Subset.rfl, h₁⟩))).2

private theorem factors (d : ℕ) :
    ∃ (V : Type) (_ : LinearOrder V) (_ : Finite V) (S : Set (Finset V)),
      IsLowerSet S ∧ ∅ ∈ S ∧ lerayNumber ℚ S = ↑(2*d) ∧
      FreeFaceBound S (3*d) ∧ ∀ s ∈ S, #s ≤ 3*d := by
  induction d with
  | zero =>
    refine ⟨Fin 0, inferInstance, inferInstance, Set.univ, fun _ _ _ _ => trivial, trivial,
      ?_, fun _ _ _ _ _ => by simp, fun s _ => by simpa using card_le_univ s⟩
    simp only [mul_zero, Nat.cast_zero]
    exact nonpos_iff_eq_zero.mp (isLeray_of_card_le (S := Set.univ)
      (R := ℚ) (d := 0) (fun s _ => by simpa using card_le_univ s)).lerayNumber_le
  | succ d ih =>
    obtain ⟨V, _, _, S, hs, he, hl, hf, hc⟩ := ih
    refine ⟨V ⊕ₗ Fin 6, inferInstance,
      Finite.of_injective ofLex ofLex.injective, join S plane,
      isLowerSet_join hs plane_lower, ⟨∅, he, ∅, plane_empty, by simp⟩, ?_, ?_, ?_⟩
    · rw [lerayNumber_join hs plane_lower ⟨_, he⟩ ⟨_, plane_empty⟩, hl, lerayNumber_plane]
      simp [Nat.mul_succ]
    · rw [Nat.mul_succ]
      exact hf.add hs plane_lower plane_bound
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      change #(pair s t) ≤ _
      rw [pair_card, Nat.mul_succ]
      exact Nat.add_le_add (hc s hs) (card_le_three ht)

/-- Theorem 1.1(b) of arXiv:0803.3520. The rational Leray number can equal `2d`
while the collapsibility number is `3d`. -/
theorem exists_lerayNumber_two_mul_collapsibilityNumber_three_mul (d : ℕ) :
    ∃ (V : Type) (_ : LinearOrder V) (_ : Finite V) (S : Set (Finset V)),
      IsLowerSet S ∧ ∅ ∈ S ∧ lerayNumber ℚ S = ↑(2*d) ∧ collapsibilityNumber S = ↑(3*d) := by
  obtain ⟨V, _, _, S, hs, he, hl, hf, hc⟩ := factors d
  exact ⟨V, inferInstance, inferInstance, S, hs, he, hl,
    le_antisymm (isCollapsible_of_card_le (Set.toFinite S) hc).collapsibilityNumber_le
      (hf.le ⟨_, he⟩)⟩

end TopComb.Leray.DimensionGaps
