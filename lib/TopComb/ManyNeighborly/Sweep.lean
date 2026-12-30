module

public import TopComb.ManyNeighborly.Switch

/-!
# Sweeping the dominoes by total weight

The pair of flips for a tag restores all faces with at most `k` vertices.
At the highest level reached, the apical faces read off the choices
on that level, including from the link of the distinguished vertex alone.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.ManyNeighborly

variable {n k : ℕ} {X Y T : Finset ℕ} {I : Finset (Finset ℕ)}
  {K : PreAbstractSimplicialComplex ℕ}

private theorem subset_strip {U : Finset ℕ} {v : ℕ} (h : T ⊆ insert v U) (hp : v ∉ T) :
    T ⊆ U :=
  fun _ hi => (mem_insert.mp (h hi)).resolve_left (ne_of_mem_of_not_mem hi hp)

theorem Ready.read_switch (h : Ready n k I X) (hk : 2 ≤ k) (hs : Stage n k I K)
    (hy : Tag n k Y) (ha : ∀ Z ∈ insert X I, weight Z ≤ weight Y) :
    mark n Y ∈ switch K n X ↔ Y ∈ insert X I := by
  have hx := h.tag
  have hw := ha X (mem_insert_self _ _)
  have hm := hs.detect Y hy (fun Z hz => ha Z (mem_insert_of_mem hz))
  have wc : weight (up (up Y)) = weight Y + k + k := by simp [hy.card]
  have cc : (up (up Y)).card = k := by simp [hy.card]
  have wm : weight (up X) = weight X + k := by rw [weight_up,hx.card]
  have cm : (up X).card = k := by rw [card_up,hx.card]
  have hn₁ : ¬up X ⊆ mark n Y := by
    intro he
    have he' := eq_of_subset_of_card_le (subset_strip he hx.no_mid) (by rw [cc,cm])
    have := congrArg weight he'
    omega
  have hn₂ : ¬insert (n+1) X ⊆ mark n Y := by
    intro he
    have he' := eq_of_subset_of_card_le
      (subset_strip ((subset_insert _ X).trans he) hx.no_left) (by rw [cc,hx.card])
    have := congrArg weight he'
    omega
  rw [hx.switch_iff, hx.out_iff hk, hm]
  constructor
  · rintro (⟨(⟨hyI,_⟩|⟨_,hf,_⟩),_⟩|⟨_,hf,_⟩)
    · exact mem_insert_of_mem hyI
    · have hh := subset_strip ((subset_insert _ (up (up Y))).trans hf) hy.no_right
      rcases (hy.spaced.shift.shift.bounds hh (cm.trans cc.symm)).2 with he|hl
      · have eq : X = Y := image_injective Nat.succ_injective
          (image_injective Nat.succ_injective he)
        exact mem_insert.mpr (.inl eq.symm)
      · rw [wc,weight_up,wm,cm] at hl
        omega
    · have hh := subset_strip ((subset_insert _ (up (up Y))).trans hf) hy.no_right
      rcases (hy.spaced.shift.shift.bounds hh (hx.card.trans cc.symm)).2 with he|hl
      · have := congrArg weight he
        omega
      · omega
  intro hy'
  refine .inl ⟨?_,hn₂⟩
  rcases mem_insert.mp hy' with rfl|hyI
  · exact .inr ⟨insert_nonempty _ _, insert_subset_insert _ subset_union_right, hn₁⟩
  · exact .inl ⟨hyI,hn₁⟩

theorem Ready.advance (h : Ready n k I X) (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (hs : Stage n k I K) : Stage n k (insert X I) (switch K n X) := by
  refine ⟨⟨h.switch_sphere hk hn hs,?_,?_⟩,
    fun _ => h.switch_top hk hs,fun _ => h.read_switch hk hs⟩
  · intro T ht
    have hx := h.tag
    have c : ∀ U : Finset ℕ, (∀ i ∈ U, i ≤ n) → insert (n+1) U ⊆ range (n+2) :=
      fun U hu => insert_subset (mem_range.mpr (by omega)) fun i hi =>
        mem_range.mpr (by have := hu i hi; omega)
    rw [hx.switch_iff,hx.out_iff hk] at ht
    rcases ht with ⟨⟨ht,_⟩|⟨_,he,_⟩,_⟩|⟨_,he,_⟩
    · exact hs.ground _ ht
    · refine he.trans (c _ fun i hi => ?_)
      exact (mem_union.mp hi).elim (fun h => (hx.middle _ h).2.le) (hx.right i)
    · refine he.trans (c _ fun i hi => ?_)
      exact (mem_union.mp hi).elim (hx.hi i) (fun h => (hx.middle _ h).2.le)
  intro T hr ht hc
  have hx := h.tag
  have hno : ¬insert (n+1) X ⊆ T := by
    intro he
    have hl := card_le_card he
    rw [card_insert_of_notMem hx.no_left,hx.card] at hl
    omega
  rw [hx.switch_iff,hx.out_iff hk]
  by_cases hu : up X ⊆ T
  · have he : up X = T := eq_of_subset_of_card_le hu (by rw [card_up,hx.card]; exact hc)
    exact .inr ⟨ht,he ▸ (show up X ⊆ insert (n+1) (tile X) from
      subset_union_right.trans (subset_insert _ _)),hno⟩
  exact .inl ⟨.inl ⟨hs.neighbor _ hr ht hc,hu⟩,hno⟩

/-- Every initial segment, with arbitrary choices at the final weight,
determines a neighborly PL sphere. -/
theorem sweep (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (hi : ∀ X ∈ I, Tag n k X)
    (hl : ∀ X ∈ I, ∀ Y, Tag n k Y → Y ∉ I → weight X ≤ weight Y) :
    ∃ K, Stage n k I K := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
  rcases I.eq_empty_or_nonempty with rfl|hnI
  · exact ⟨_,initial hk hn⟩
  obtain ⟨X,hx,hmax⟩ := I.exists_max_image weight hnI
  have htag := hi _ hx
  have ready : Ready n k (I.erase X) X := by
    refine ⟨htag,notMem_erase _ _,fun _ hy => hmax _ (mem_of_mem_erase hy),?_⟩
    intro Y hy hny
    by_cases e : Y = X
    · exact e ▸ le_rfl
    · exact hl _ hx Y hy (fun hm => hny (mem_erase.mpr ⟨e,hm⟩))
  obtain ⟨K,hK⟩ := ih (I.erase X) (erase_ssubset hx)
    (fun _ hy => hi _ (mem_of_mem_erase hy))
    (fun Z hz Y hy hny => (ready.before Z hz).trans (ready.after Y hy hny))
  exact ⟨_,by simpa only [insert_erase hx] using ready.advance hk hn hK⟩

end TopComb.ManyNeighborly
