module

public import TopComb.Convex.NetworkRank
import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balancing the endpoints of a one-dimensional face
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.Network

variable {V E : Type*} {G : Network V E} {h : E → ℝ} {F : Finset E} {i j : E}

variable {p q : V → ℝ}

theorem Free.sub (hp : G.Free F p) (hq : G.Free F q) : G.Free F (p - q) := by
  intro e he
  simp only [grad, Pi.sub_apply]
  linarith [show p (G.dst e) - p (G.src e) = 0 from hp e he,
    show q (G.dst e) - q (G.src e) = 0 from hq e he]

theorem Simple.normal (hs : G.Simple h) (hi : i ∉ F) (hv : G.Valid h (insert i F)) :
    ∃ p, G.Free F p ∧ G.grad p i = 1 := by
  obtain ⟨p,hp⟩ := hs _ hv (fun j => if j = i then -1 else 0)
  refine ⟨p, fun j hj => ?_, ?_⟩
  · simpa [show j ≠ i by rintro rfl; contradiction] using hp j (mem_insert_of_mem hj)
  · have h := hp i (mem_insert_self ..)
    simp only [ite_true] at h
    linarith

variable [Fintype E]

/-- Move against a free potential until another constraint becomes tight. -/
theorem link_pos_of_grad (hf : G.Valid h F) (hp : G.Free F p)
    (hi : ∃ i, 0 < G.grad p i) : ∃ i ∈ G.link h F, 0 < G.grad p i := by
  obtain ⟨q,hq,he⟩ := hf
  let A := univ.filter fun i => 0 < G.grad p i
  have ha : A.Nonempty := by simpa [A, Finset.Nonempty] using hi
  obtain ⟨i,hi,hm⟩ := exists_min_image A (fun e => (h e + G.grad q e) / G.grad p e) ha
  let t := (h i + G.grad q i) / G.grad p i
  have hpi : 0 < G.grad p i := (mem_filter.mp hi).2
  have ht := show 0 ≤ t from div_nonneg (hq i) hpi.le
  have hv (e : E) : G.grad (q - t • p) e = G.grad q e - t * G.grad p e := by
    simp only [grad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨i, (G.mem_link).mpr ⟨fun h => hpi.ne (hp i h).symm, q - t • p, ?_, ?_⟩, hpi⟩
  · intro j
    rw [hv, ← add_sub_assoc, sub_nonneg]
    rcases lt_or_ge 0 (G.grad p j) with hj|hj
    · exact (le_div_iff₀ hj).mp (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht hj).trans (hq j)
  · intro j hj
    rw [hv, ← add_sub_assoc]
    rcases mem_insert.mp hj with rfl|hj
    · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hpi.ne').symm
    · rw [hp j hj,he j hj,mul_zero,sub_zero]

theorem link_nonempty [Fintype V] (hb : G.Bounded) (hf : G.Valid h F)
    (hc : F.card+2 ≤ Fintype.card V) : (G.link h F).Nonempty := by
  obtain ⟨p,hp,a,b,hab⟩ := G.exists_free F hc
  have h : ∃ i, 0 < G.grad p i := by
    by_contra! h
    have hs := hb (-p) (by
      intro i
      simp only [grad, Pi.neg_apply]
      have hh := h i
      unfold grad at hh
      linarith) a b
    exact hab (by simpa using hs)
  obtain ⟨i,hi,_⟩ := link_pos_of_grad hf hp h
  exact ⟨_,hi⟩

theorem link_unique (hs : G.Simple h) (hi : i ∈ G.link h F) (hj : j ∈ G.link h F)
    (he : ∀ v, G.Free F v → G.grad v i = G.grad v j) : i = j := by
  obtain ⟨hi,qi,pi,ei⟩ := G.mem_link.mp hi
  obtain ⟨hj,qj,pj,ej⟩ := G.mem_link.mp hj
  have heq := he (qi-qj) (by
    intro k hk
    have h1 := ei k (mem_insert_of_mem hk)
    have h2 := ej k (mem_insert_of_mem hk)
    simp only [grad,Pi.sub_apply] at *
    linarith)
  have hv : G.Valid h (insert i (insert j F)) := by
    refine ⟨qj,pj,fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl|hk
    · have h1 := ei k (mem_insert_self ..)
      have h2 := ej j (mem_insert_self ..)
      have h3 := pi j
      have h4 := pj k
      simp only [grad,Pi.sub_apply] at heq h1 h2 h3 h4 ⊢
      linarith
    · exact ej k hk
  by_contra hne
  obtain ⟨v,hv',hi'⟩ := hs.normal (by simp [hne,hi]) hv
  have hx := he v (fun k hk => hv' k (mem_insert_of_mem hk))
  rw [hi',hv' j (mem_insert_self ..)] at hx
  exact one_ne_zero hx

theorem Simple.bit (hs : G.Simple h) (hi : i ∈ G.link h F) :
    ∃ p, G.Free F p ∧ G.grad p i = 1 ∧ ∀ v, p v = 0 ∨ p v = 1 := by
  obtain ⟨v,hv,hvi⟩ := hs.normal (G.mem_link.mp hi).1 (G.mem_link.mp hi).2
  have hn : v (G.src i) ≠ v (G.dst i) := by unfold grad at hvi; linarith
  refine ⟨fun a => if v a = v (G.dst i) then 1 else 0, fun j hj => ?_,
    by simp [grad, hn], fun a => by dsimp; split <;> simp⟩
  simp [grad, show v (G.dst j) = v (G.src j) from sub_eq_zero.mp (hv j hj)]

variable [Fintype V]

theorem link_balance (hb : G.Bounded) (hs : G.Simple h) (hf : G.Valid h F)
    (hc : F.card + 2 = Fintype.card V) (hp : G.Free F p) :
    ∑ i ∈ G.link h F, G.grad p i = 0 := by
  obtain ⟨i,hi⟩ := link_nonempty hb hf hc.le
  obtain ⟨b,hb',hbi,hbits⟩ := hs.bit hi
  have fac (q : V → ℝ) (hq : G.Free F q) (j : E) :
      G.grad q j = G.grad q i * G.grad b j := by
    obtain ⟨hne,hv⟩ := G.mem_link.mp hi
    have ha : G.Free (insert i F) (q - G.grad q i • b) := by
      intro k hk
      rw [show G.grad (q - G.grad q i • b) k = G.grad q k - G.grad q i * G.grad b k by
        simp only [grad,Pi.sub_apply, Pi.smul_apply,smul_eq_mul]; ring]
      rcases mem_insert.mp hk with rfl|hk
      · rw [hbi,mul_one,sub_self]
      · rw [hq k hk,hb' k hk,mul_zero,sub_zero]
    have hx := hs.flat hv (by rw [card_insert_of_notMem hne]; omega) _ ha j
    simp only [grad, Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hx ⊢
    linarith
  have neg : ∃ j, 0 < G.grad (-b) j := by
    by_contra! h
    have hh := hb b (fun k => by
      have := h k
      simp only [grad, Pi.neg_apply] at this ⊢
      linarith) (G.dst i) (G.src i)
    unfold grad at hbi
    linarith
  obtain ⟨j,hj,hj'⟩ := link_pos_of_grad hf (p := -b) (fun k hk => by
    simp [grad,sub_eq_zero.mp (show b (G.dst k)-b (G.src k)=0 from hb' k hk)]) neg
  have hbj : G.grad b j = -1 := by
    simp only [grad, Pi.neg_apply] at hj' ⊢
    rcases hbits (G.dst j) with h|h <;> rcases hbits (G.src j) with g|g <;> linarith
  have hij : i ≠ j := by rintro rfl; linarith
  have he : G.link h F = {i,j} := by
    refine Subset.antisymm (fun k hk => ?_) (by intro e he; simp only [mem_insert,mem_singleton] at he; rcases he with rfl|rfl <;> assumption)
    obtain ⟨q,hq,hqk⟩ := hs.normal (G.mem_link.mp hk).1 (G.mem_link.mp hk).2
    have hc' : G.grad b k ≠ 0 := by
      intro hk'
      have := fac q hq k
      rw [hk',mul_zero,hqk] at this
      exact one_ne_zero this
    have hu : G.grad b k = 1 ∨ G.grad b k = -1 := by
      unfold grad at hc' ⊢
      rcases hbits (G.dst k) with h|h <;> rcases hbits (G.src k) with g|g 
      · exfalso; apply hc';rw [h,g,sub_self]
      · right; rw [h,g,zero_sub]
      · left; rw [h,g,sub_zero]
      · exfalso; apply hc'; rw [h,g,sub_self]
    simp only [mem_insert,mem_singleton]
    rcases hu with h|h
    · left; exact link_unique hs hk hi fun v hv => by rw [fac v hv k,h,mul_one]
    · right; exact link_unique hs hk hj fun v hv => by rw [fac v hv k,fac v hv j,h,hbj]
  rw [he,sum_pair hij,fac p hp j,hbj]
  ring

end TopComb.Network
