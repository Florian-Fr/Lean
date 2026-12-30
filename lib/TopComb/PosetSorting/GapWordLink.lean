module

public import TopComb.PosetSorting.GapWordTies
public import TopComb.Convex.NetworkBalance
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive tied edges on a simple refinement

If a potential jump on a tied edge is positive, subtract a function of
rank to obtain a free direction, then move in the opposite direction
until another tied edge becomes tight. Local feasibility lifts to the
refined network. All positive tied edges have the same difference on
every free potential, so at most one can belong to the link.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace TopComb.PosetSorting.GapModel

variable {V E Q : Type*} {P : GapModel V E} {F : Finset E} {h : E → ℝ}
    {k l u : ℕ} {J : V → Fin (k+l+u+4)} {g : V → ℝ} {i j : E}

/-- Local lifting, as supplied by the simple refinement of `P.base`. -/
def LiftsLocal (P : GapModel V E) (h : E → ℝ) : Prop :=
  ∀ D F, P.G.Strict P.base D → F ⊆ D →
    (∃ p, (∀ e ∈ D, 0 ≤ h e + P.G.grad p e) ∧ ∀ e ∈ F, h e + P.G.grad p e = 0) →
    P.G.Valid h F

/-- An increasing edge tied by the current ranking. -/
def Rising (P : GapModel V E) {n : ℕ} (J : V → Fin n) (g : V → ℝ) (i : E) : Prop :=
  i ∉ P.B ∧ J (P.G.src i) = J (P.G.dst i) ∧ 0 < P.G.grad g i

variable [Fintype V] [Fintype E]

theorem exists_rising_link (hj : J ∈ P.words F k l u) (hf : P.G.Valid h F)
    (hlift : P.LiftsLocal h) (hg : P.G.Free (F \ P.B) g) (hi : P.Rising J g i) :
    ∃ e ∈ P.G.link h F, P.Rising J g e := by
  obtain ⟨q,hq,hB,heq⟩ := free_on_ties hj hg
  obtain ⟨p,hp,hp'⟩ := hf
  let A := (P.ties J).filter fun e => 0 < P.G.grad q e
  have ha : A.Nonempty := ⟨i,mem_filter.2 ⟨by rw [ties,mem_filter_univ]; exact .inr hi.2.1,
    by rw [heq i hi.2.1]; exact hi.2.2⟩⟩
  obtain ⟨e,he,hm⟩ := A.exists_min_image (fun e => (h e + P.G.grad p e) / P.G.grad q e) ha
  obtain ⟨ht,hpos⟩ := mem_filter.1 he
  have hn : e ∉ P.B := fun he' => hpos.ne (hB e he').symm
  have ht' := ht
  rw [ties,mem_filter_univ] at ht'
  have he' := ht'.resolve_left hn
  have hne : e ∉ F := fun he' => hpos.ne (hq e he').symm
  let w := (h e + P.G.grad p e) / P.G.grad q e
  have hw : 0 ≤ w := div_nonneg (hp _) hpos.le
  have hv (j) : P.G.grad (p - w • q) j = P.G.grad p j - w * P.G.grad q j := by
    simp only [Network.grad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨e, P.G.mem_link.mpr ⟨hne, ?_⟩,hn,he', ?_⟩
  · apply hlift (P.ties J) _ (strict_ties hj) (insert_subset ht (subset_ties hj))
    refine ⟨p - w • q,?_,?_⟩
    · intro j hj'
      rw [hv,← add_sub_assoc,sub_nonneg]
      rcases lt_or_ge 0 (P.G.grad q j) with hpj|hpj
      · exact (le_div_iff₀ hpj).mp (hm j (mem_filter.2 ⟨hj',hpj⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hw hpj).trans (hp j)
    · intro j hj'
      rw [hv,← add_sub_assoc]
      rcases mem_insert.1 hj' with rfl|hj'
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hpos.ne').symm
      · rw [hq j hj',hp' j hj',mul_zero,sub_zero]
  · rwa [← heq e he']

omit [Fintype V] [Fintype E] in
private theorem rising_sign {π : V → Q} {a b : V} (hp : Projection P F π)
    (ht : RankTie π J a b) (hg : P.G.Free (F \ P.B) g) (hi : P.Rising J g i) :
    (π (P.G.src i) = π a ∧ π (P.G.dst i) = π b ∧ g a < g b) ∨
    (π (P.G.src i) = π b ∧ π (P.G.dst i) = π a ∧ g b < g a) := by
  have hlt := sub_pos.mp hi.2.2
  have hne : π (P.G.src i) ≠ π (P.G.dst i) := fun he => hlt.ne (hp.desc _ hg _ _ he)
  rcases ht.only _ _ hi.2.1 hne with he|he
  · left
    exact ⟨he.1,he.2,by rwa [hp.desc _ hg _ _ he.1,hp.desc _ hg _ _ he.2] at hlt⟩
  · right
    exact ⟨he.1,he.2,by rwa [hp.desc _ hg _ _ he.1,hp.desc _ hg _ _ he.2] at hlt⟩

theorem rising_agree (hs : P.G.Simple h) (hf : P.G.Valid h F) (hB : P.B ⊆ F)
    (hcard : Fintype.card V = F.card + k+l+u+2) (hj : J ∈ P.words F k l u)
    (hg : P.G.Free (F \ P.B) g) (hi : P.Rising J g i) (hj' : P.Rising J g j)
    (v : V → ℝ) (hv : P.G.Free (F \ P.B) v) :
    P.G.grad v i = P.G.grad v j := by
  obtain ⟨Q,hQ,π,hp,hc⟩ := face_projection hs hf hB (n := k+l+u+2) (by omega)
  have hJ := (mem_words_iff.1 hj).1
  obtain ⟨a,b,ht⟩ := exists_rankTie hp.surj hc hJ.surj (hJ.desc hp)
  rcases rising_sign hp ht hg hi with ⟨ha,hb,hlt⟩|⟨ha,hb,hlt⟩ <;>
    rcases rising_sign hp ht hg hj' with ⟨ha',hb',hlt'⟩|⟨ha',hb',hlt'⟩
  · rw [Network.grad,Network.grad,hp.desc _ hv _ _ ha,hp.desc _ hv _ _ hb,
      hp.desc _ hv _ _ ha',hp.desc _ hv _ _ hb']
  · exact (lt_asymm hlt hlt').elim
  · exact (lt_asymm hlt hlt').elim
  · rw [Network.grad,Network.grad,hp.desc _ hv _ _ ha,hp.desc _ hv _ _ hb,
      hp.desc _ hv _ _ ha',hp.desc _ hv _ _ hb']

omit [Fintype V] in
private theorem weight_le {n : ℕ} {J : V → Fin n} (g : V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hh : ∀ i, P.Rising J g i → P.G.grad g i ≤ c) : P.weight g J ≤ c := by
  unfold weight
  refine sup'_le _ _ fun w hw => ?_
  rcases mem_insert.1 hw with rfl|hw
  · exact hc
  obtain ⟨e,he,rfl⟩ := mem_image.1 hw
  obtain ⟨he,ht⟩ := (mem_filter_univ _).1 he
  rcases lt_or_ge 0 (P.G.grad g e) with hp|hp
  · exact hh e ⟨he,ht,hp⟩
  · exact hp.trans hc

/-- At a fixed shorter word the weight is the sum over its tied link edges. -/
theorem weight_link (hs : P.G.Simple h) (hf : P.G.Valid h F) (hB : P.B ⊆ F)
    (hcard : Fintype.card V = F.card + k+l+u+2) (hlift : P.LiftsLocal h)
    (hn : ∀ e ∉ P.B, 0 ≤ P.G.grad g e) (hg : P.G.Free (F \ P.B) g)
    (hj : J ∈ P.words F k l u) :
    P.weight g J = ∑ e ∈ P.G.link h F, if J (P.G.src e) = J (P.G.dst e)
      then P.G.grad g e else 0 := by
  have hnb (e) (he : e ∈ P.G.link h F) : e ∉ P.B := fun h => (P.G.mem_link.1 he).1 (hB h)
  by_cases hpos : ∃ i, P.Rising J g i
  · obtain ⟨i,hi⟩ := hpos
    obtain ⟨e,he,hr⟩ := exists_rising_link hj hf hlift hg hi
    rw [sum_eq_single_of_mem e he, ite_eq_left hr.2.1]
    · refine le_antisymm (weight_le (P := P) (J := J) g hr.2.2.le
        (fun j h' => (rising_agree hs hf hB hcard hj hg h' hr g hg).le)) ?_
      unfold weight
      apply le_sup' (b := P.G.grad g e) id
      exact mem_insert_of_mem (mem_image.2 ⟨e,(mem_filter_univ _).2 ⟨hr.1,hr.2.1⟩,rfl⟩)
    · intro j hj' hne
      split
      · rename_i ht
        by_contra hne'
        have hr' : P.Rising J g j := ⟨hnb j hj',ht,
          lt_of_le_of_ne (hn j (hnb j hj')) (Ne.symm hne')⟩
        apply hne
        refine Network.link_unique hs hj' he fun v hv => ?_
        exact rising_agree hs hf hB hcard hj hg hr' hr v (fun a ha => hv a (mem_sdiff.1 ha).1)
      · rfl
  · rw [sum_eq_zero]
    · refine le_antisymm (weight_le (P := P) (J := J) g le_rfl (fun i hi => (hpos ⟨i,hi⟩).elim)) ?_
      unfold weight
      exact le_sup' id (mem_insert_self _ _)
    · intro e he
      split
      · rename_i ht
        refine le_antisymm (not_lt.mp fun h => hpos ⟨e,hnb e he,ht,h⟩) (hn e (hnb e he))
      · rfl

private theorem words_insert_eq (P : GapModel V E) (F : Finset E) (k l u : ℕ)
    (i : E) (hi : i ∉ P.B) :
    (P.words F k l u).filter (fun J => J (P.G.src i) = J (P.G.dst i)) =
      P.words (insert i F) k l u := by
  ext J
  rw [mem_filter,mem_words_iff,mem_words_iff]
  constructor
  · rintro ⟨⟨hJ,hg⟩,he⟩
    refine ⟨⟨hJ.surj,hJ.first,hJ.last,hJ.mono,fun e he' => ?_⟩,hg⟩
    obtain ⟨he',hne⟩ := mem_sdiff.1 he'
    rcases mem_insert.1 he' with rfl|hf
    · exact he
    · exact hJ.tight e (mem_sdiff.2 ⟨hf,hne⟩)
  · rintro ⟨hJ,hg⟩
    refine ⟨⟨⟨hJ.surj,hJ.first,hJ.last,hJ.mono,fun e he => ?_⟩,hg⟩,?_⟩
    · obtain ⟨he,he'⟩ := mem_sdiff.1 he
      exact hJ.tight e (mem_sdiff.2 ⟨mem_insert_of_mem he,he'⟩)
    · exact hJ.tight i (mem_sdiff.2 ⟨mem_insert_self ..,hi⟩)

/-- Sum over the refined link by grouping each tied word with its extra edge. -/
theorem weight_link_sum (P : GapModel V E) (k l u : ℕ)
    (hs : P.G.Simple h) (hf : P.G.Valid h F) (hB : P.B ⊆ F)
    (hcard : Fintype.card V = F.card + k+l+u+2) (hlift : P.LiftsLocal h)
    (hn : ∀ e ∉ P.B, 0 ≤ P.G.grad g e) (hg : P.G.Free (F \ P.B) g) :
    (∑ J ∈ P.words F k l u, P.weight g J) =
    ∑ e ∈ P.G.link h F, P.G.grad g e * (#(P.words (insert e F) k l u) : ℝ) := by
  rw [sum_congr rfl (fun _ hj => weight_link hs hf hB hcard hlift hn hg hj), sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hne : e ∉ P.B := fun h => (P.G.mem_link.1 he).1 (hB h)
  rw [← sum_filter,words_insert_eq P F k l u e hne,sum_const,nsmul_eq_mul,mul_comm]

/-- Link recurrence for two prescribed gaps and a free potential. -/
theorem word_link_recurrence (P : GapModel V E) (k l u : ℕ)
    (hs : P.G.Simple h) (hf : P.G.Valid h F) (hB : P.B ⊆ F)
    (hcard : Fintype.card V = F.card + k+l+u+2) (hb : Bounds P) (hlift : P.LiftsLocal h)
    (hn : ∀ e ∉ P.B, 0 ≤ P.G.grad g e) (hg : P.G.Free (F \ P.B) g) :
    (∑ e ∈ P.G.link h F, P.G.grad g e * (#(P.words (insert e F) k l u) : ℝ)) =
      (g P.y - g P.x) * (#(P.words F (k+1) l u) : ℝ) +
      (g P.z - g P.y) * (#(P.words F k (l+1) u) : ℝ) +
      ((g P.t - g P.o) - (g P.z - g P.x)) * (#(P.words F k l (u+1)) : ℝ) := by
  rw [← P.weight_link_sum k l u hs hf hB hcard hlift hn hg]
  exact P.word_recurrence_of_simple k l u hs hf hB hcard hb hn hg

end TopComb.PosetSorting.GapModel
