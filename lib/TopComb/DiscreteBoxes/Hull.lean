module

public import TopComb.DiscreteBoxes.Helly
public import TopComb.AbstractConvexity.WeakColorfulHelly
import Mathlib.Combinatorics.Pigeonhole

/-!
# Box hulls and intermixing

The proof of Proposition 2.7 of arXiv:2404.14308 gives the singleton Radon lemma
from the discrete Helly theorem. The separation arguments for Lemmas 4.2, 4.3 and
4.6 use the signed coordinate directions.
-/

@[expose] public section

open Finset TopComb.AbstractConvexity

namespace TopComb.DiscreteBoxes

variable {d : ℕ} {S : Set (Fin d → ℝ)}

/-- The box hull, Definition 2.3 of arXiv:2404.14308. Each signed coordinate of
a point of the hull is bounded above by that coordinate of some point of the set. -/
def boxHull (S : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∀ i, ∃ y ∈ S, boxDirections i x ≤ boxDirections i y}

theorem subset_boxHull (S : Set (Fin d → ℝ)) : S ⊆ boxHull S :=
  fun x hx _ => ⟨x, hx, le_rfl⟩

theorem isIntervalProduct_boxHull (S : Set (Fin d → ℝ)) :
    Piercing.IsIntervalProduct (boxHull S) := by
  let I := fun i : Fin d => {a : ℝ | (∃ y ∈ S, y i ≤ a) ∧ ∃ z ∈ S, a ≤ z i}
  refine ⟨I, fun i => ⟨?_⟩, ?_⟩
  · rintro _ ⟨⟨y, hy, hy'⟩, -⟩ _ ⟨-, z, hz, hz'⟩ _ ⟨h₁, h₂⟩
    exact ⟨⟨y, hy, hy'.trans h₁⟩, z, hz, h₂.trans hz'⟩
  ext x
  rw [Set.mem_univ_pi]
  constructor
  · intro hx i
    obtain ⟨y, hy, hxy⟩ := hx (false, i)
    exact ⟨⟨y, hy, neg_le_neg_iff.1 hxy⟩, hx (true, i)⟩
  rintro hx ⟨b, i⟩
  obtain ⟨⟨y, hy, hyx⟩, h⟩ := hx i
  cases b
  · exact ⟨y, hy, neg_le_neg hyx⟩
  exact h

/-- The coordinate description equals the intersection in Definition 2.3
of arXiv:2404.14308. -/
theorem boxHull_eq_sInter (S : Set (Fin d → ℝ)) :
    boxHull S = ⋂₀ {B | Piercing.IsIntervalProduct B ∧ S ⊆ B} := by
  refine Set.Subset.antisymm (fun x hx B hB => ?_)
    (Set.sInter_subset_of_mem ⟨isIntervalProduct_boxHull S, subset_boxHull S⟩)
  by_contra h
  obtain ⟨i, hi⟩ := isDirectional_of_isIntervalProduct hB.1 x h
  obtain ⟨y, hy, hxy⟩ := hx i
  exact (hi y (hB.2 hy)).not_ge hxy

/-- **Singleton Radon lemma**, Lemma 2.4 of arXiv:2404.14308, by the argument
of Proposition 2.7. The point set can be infinite. -/
theorem exists_mem_boxHull_sdiff (hs : (↑(2 * d + 1) : ℕ∞) ≤ S.encard) :
    ∃ x ∈ S, x ∈ boxHull (S \ {x}) := by
  obtain ⟨f, hf, hfi⟩ := (Set.le_encard_iff_exists_fin_injective S _).1 hs
  let A := Set.range f
  let B := fun i => boxHull (A \ {f i})
  obtain ⟨x, ⟨i, rfl⟩, hx⟩ := halman (B := B) (fun _ => isIntervalProduct_boxHull _)
    (by simp) A (fun t ht => by
      obtain ⟨j, hj⟩ : ∃ j, j ∉ t := by
        by_contra! h
        simp [eq_univ_of_forall h] at ht
      exact ⟨f j, Set.mem_range_self j, fun k hk => subset_boxHull _
        ⟨Set.mem_range_self j, fun he => hj ((hfi he).symm ▸ hk)⟩⟩)
  refine ⟨f i, hf i, fun j => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hx i j
  obtain ⟨k, rfl⟩ := hy.1
  exact ⟨_, ⟨hf k, hy.2⟩, hxy⟩

variable {ι I : Type*}

/-- **Intermixing box lemma**, Lemma 4.2 of arXiv:2404.14308. The map `g` labels
the entries of the joint multiset by their parts. A closed axis halfspace containing
at least a `1/(2d)` fraction of the entries must meet each part. -/
theorem exists_mem_boxHull_of_intermixed [Fintype I] [Nonempty I] (hd : 0 < d)
    (f : I → Fin d → ℝ) (g : I → ι)
    (h : ∀ i b, Fintype.card I ≤ 2 * d * #{a | b ≤ boxDirections i (f a)} →
      ∀ j, ∃ a, g a = j ∧ b ≤ boxDirections i (f a)) :
    ∃ a, ∀ j, f a ∈ boxHull (f '' (g ⁻¹' {j})) := by
  let : NeZero d := ⟨hd.ne'⟩
  by_contra! he
  choose j hj using he
  choose i hi using fun a => not_forall.1 (hj a)
  have hpos : 0 < (2 * d : ℚ) := by positivity
  obtain ⟨l, hl⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card i
    (b := Fintype.card I / (2 * d : ℚ)) (by simp [nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne'])
  rw [div_le_iff₀ hpos, mul_comm] at hl
  let T := univ.filter fun a => i a = l
  have hT : Fintype.card I ≤ 2 * d * #T := by exact_mod_cast hl
  obtain ⟨a, ha, hmin⟩ := T.exists_min_image (fun a => boxDirections l (f a))
    (card_pos.1 (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hT)))
  obtain ⟨u, hu, huv⟩ := h l (boxDirections l (f a)) (hT.trans (Nat.mul_le_mul_left _
    (card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, hmin z hz⟩))) (j a)
  exact hi a ⟨f u, ⟨u, hu, rfl⟩, by rwa [(mem_filter.1 ha).2]⟩

private theorem hull_subset_boxHull [NeZero d] {A : Set S} {x : S}
    (h : x ∈ (directionalConvexity
      (fun i => ⇑(boxDirections i) ∘ (Subtype.val : S → _))).hull A) :
    x.val ∈ boxHull (Subtype.val '' A) := by
  have hs : A ⊆ Subtype.val ⁻¹' boxHull (Subtype.val '' A) :=
    fun _ hx => subset_boxHull _ (Set.mem_image_of_mem _ hx)
  exact (directionalConvexity _).hull_min hs
    ((isDirectional_of_isIntervalProduct (isIntervalProduct_boxHull _)).preimage _) h

private theorem disjoint_boxHull {A B : Set (Fin d → ℝ)} (i : Bool × Fin d) (b : ℝ)
    (ha : ∀ x ∈ A, boxDirections i x < b) (hb : ∀ x ∈ B, ¬ boxDirections i x < b) :
    Disjoint (boxHull A) (boxHull B) := by
  refine Set.disjoint_left.2 fun x hx hy => ?_
  obtain ⟨y, hyA, hxy⟩ := hx i
  let j := (!i.1, i.2)
  obtain ⟨z, hzB, hxz⟩ := hy j
  have hz : boxDirections i z ≤ boxDirections i x := by
    rcases i with ⟨_ | _, k⟩
    · exact neg_le_neg hxz
    exact neg_le_neg_iff.1 hxz
  exact hb z hzB (lt_of_le_of_lt (hz.trans hxy) (ha y hyA))

/-- **Intermixing lemma**, Lemma 4.3 of arXiv:2404.14308. Each entry belongs to
the ambient point set `S`. The separating pair has disjoint hulls even when only
one of the two parts is restricted to the chosen indices. -/
theorem intermixing [Fintype ι] [Nonempty ι] [Fintype I] [Nonempty I] (hd : 0 < d)
    (f : ι → I → S) :
    (∃ x ∈ S, ∀ j, x ∈ boxHull (Set.range fun a => (f j a).val)) ∨
      ∃ m n, m ≠ n ∧ ∃ T : Finset I, Fintype.card I ≤ 2 * d * #T ∧
        Disjoint (boxHull (Set.range fun a => (f m a).val))
          (boxHull ((fun a => (f n a).val) '' (T : Set I))) := by
  let : NeZero d := ⟨hd.ne'⟩
  let L := fun i => ⇑(boxDirections i) ∘ (Subtype.val : S → _)
  let C := directionalConvexity L
  rcases (⋂ j, C.hull (Set.range (f j))).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · obtain ⟨m, n, hmn, _, ⟨i, b, rfl⟩, hm, T, hT, hn⟩ :=
      exists_separated_of_iInter_hull_eq_empty
        (hellyBound_of_radonNumber_le (radonNumber_directional_le L))
        (separates_directional L) f he
    refine .inr ⟨m, n, hmn, T, by simpa using hT, disjoint_boxHull i b ?_ ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact hm a
    rintro _ ⟨a, ha, rfl⟩
    exact hn a ha
  refine .inl ⟨x, x.2, fun j => ?_⟩
  rw [← Function.comp_def (Subtype.val : S → _) (f j), Set.range_comp]
  exact hull_subset_boxHull (Set.mem_iInter.1 hx j)

/-- **Trimming a complete multipartite hypergraph**, Lemma 4.6 of arXiv:2404.14308.
Each part of the subhypergraph has `q` vertices. Its point labels come from the
original hypergraph by restriction along the embeddings `φ`. -/
theorem exists_inter_or_disjoint_pairs [Fintype ι] (i : ι)
    (hd : 0 < d) {r : ℕ} (hr : 1 ≤ r) (q : ℕ) :
    ∃ t, q ≤ t ∧ ∀ (S : Set (Fin d → ℝ)) (f : (ι → Fin t) → S),
      (∃ A : Finset (Fin t), #A = r ∧ ∃ x ∈ S,
        ∀ w ∈ A, x ∈ boxHull ((fun e => (f e).val) '' {e | e i = w})) ∨
      ∃ φ : ι → Fin q ↪ Fin t, ∀ A : Finset (Fin q), #A = r →
        ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧
          let g := fun e : ι → Fin q => (f fun j => φ j (e j)).val
          Disjoint (boxHull (g '' {e | e i = u})) (boxHull (g '' {e | e i = v})) := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨t, ht, h⟩ := exists_inter_nonempty_or_isSeparablePart i
    (Fintype.card (Bool × Fin d) + 1 - 1) q hr
  refine ⟨t, ht, fun S f => ?_⟩
  let L := fun i => ⇑(boxDirections i) ∘ (Subtype.val : S → _)
  rcases h (hellyBound_of_radonNumber_le (radonNumber_directional_le L))
      (separates_directional L) f with ⟨A, hA, x, hx⟩ | ⟨φ, hφ⟩
  · refine .inl ⟨A, hA, x, x.2, fun w hw => ?_⟩
    rw [← Function.comp_def (Subtype.val : S → _) f, Set.image_comp]
    exact hull_subset_boxHull (Set.mem_iInter₂.1 hx w hw)
  refine .inr ⟨φ, fun A hA => ?_⟩
  obtain ⟨u, hu, v, hv, huv, _, ⟨l, b, rfl⟩, h₁, h₂⟩ := hφ A hA
  refine ⟨u, hu, v, hv, huv, disjoint_boxHull l b ?_ ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    exact h₁ e he
  rintro _ ⟨e, he, rfl⟩
  exact h₂ e he

end TopComb.DiscreteBoxes
