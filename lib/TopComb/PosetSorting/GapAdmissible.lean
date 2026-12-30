module

public import TopComb.PosetSorting.GapSupports
public import TopComb.PosetSorting.GapWordRecurrence
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Support directions and the four-rank words

Normalize a feasible potential to vanish at the bottom vertex and round it
down. The two unit differences and the total difference of three are
preserved, so the rounded labels form a surjective word on four ranks.
Its three successive cuts realize the three support directions. On a flat
face these labels are unique.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.PosetSorting.GapModel

variable {V E : Type*} {P : GapModel V E} {F : Finset E} {h : E → ℝ}

private theorem base_data (hb : P.Bounds) (hB : P.B ⊆ F) (hv : P.G.Valid P.base F) :
    ∃ p : V → ℝ, p P.o = 0 ∧ p P.t = 3 ∧ p P.y = p P.x + 1 ∧
      p P.z = p P.y + 1 ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 3) ∧
      (∀ e ∉ P.B, p (P.G.src e) ≤ p (P.G.dst e)) ∧
      ∀ e ∈ F \ P.B, p (P.G.src e) = p (P.G.dst e) := by
  obtain ⟨q,hq,he⟩ := hv
  have ha := he P.a (hB (by simp [B]))
  have hb' := he P.b (hB (by simp [B]))
  have hc := he P.c (hB (by simp [B]))
  simp [base,B,P.ab,P.ac,P.bc,Network.grad,P.sa,P.da,P.sb,P.db,P.sc,P.dc] at ha hb' hc
  have hz (e) (he : e ∉ P.B) : P.base e = 0 := by
    have hne : e ≠ P.c := by rintro rfl; simp [B] at he
    simp [base,hne,he]
  have hm (e) (he : e ∉ P.B) : q (P.G.src e) ≤ q (P.G.dst e) := by
    have := hq e
    rwa [hz e he,zero_add,Network.grad,sub_nonneg] at this
  refine ⟨fun i => q i - q P.o,sub_self _,by linarith,by linarith,by linarith,
    fun i => ?_,fun e he => by dsimp; linarith [hm e he],fun e h => ?_⟩
  · constructor
    · by_cases h : i = P.o
      · simp [h]
      obtain ⟨e,h₁,h₂,h₃⟩ := hb.bot i h
      have := hm e h₁
      rw [h₂,h₃] at this
      exact sub_nonneg.mpr this
    · by_cases h : i = P.t
      · rw [h]; linarith
      obtain ⟨e,h₁,h₂,h₃⟩ := hb.top i h
      have := hm e h₁
      rw [h₂,h₃] at this
      linarith
  · obtain ⟨he₁,he₂⟩ := mem_sdiff.mp h
    have := he e he₁
    rw [hz e he₂,zero_add,Network.grad,sub_eq_zero] at this
    simp only [this]

variable [Fintype V] [Fintype E]

/-- Rounding the normalized potential down gives all four ranks. -/
theorem words_zero_nonempty (hb : P.Bounds) (hB : P.B ⊆ F) (hv : P.G.Valid P.base F) :
    (P.words F 0 0 0).Nonempty := by
  obtain ⟨p,ho,ht,hx,hy,hp,hm,he⟩ := base_data hb hB hv
  let R : V → Fin 4 := fun i =>
    ⟨⌊p i⌋₊, by
      have := Nat.floor_mono (hp i).2
      norm_num at this
      omega⟩
  have h₀ : (R P.o).val = 0 := by simp [R,ho]
  have h₃ : (R P.t).val = 3 := by norm_num [R,ht]
  have h₁ : (R P.y).val = (R P.x).val + 1 := by
    simp only [R,hx,Nat.floor_add_one (hp P.x).1]
  have h₂ : (R P.z).val = (R P.y).val + 1 := by
    simp only [R,hy,Nat.floor_add_one (hp P.y).1]
  have hs : Function.Surjective R := by
    intro k
    have hk : k = R P.o ∨ k = R P.t ∨ k = R P.x ∨ k = R P.y ∨ k = R P.z := by omega
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact ⟨P.o,rfl⟩
    · exact ⟨P.t,rfl⟩
    · exact ⟨P.x,rfl⟩
    · exact ⟨P.y,rfl⟩
    · exact ⟨P.z,rfl⟩
  refine ⟨R, mem_words_iff.mpr ⟨hb.base hs ?_ ?_,h₁,h₂⟩⟩
  · exact fun e h => Nat.floor_mono (hm e h)
  · intro e h
    apply Fin.ext
    exact congrArg Nat.floor (he e h)


private theorem valid_cut {R : V → Fin 4} (hw : R ∈ P.words F 0 0 0)
    (n : ℕ) (hn : n < 3) (h : E → ℝ)
    (ha : h P.a = if n = (R P.x).val then 1 else 0)
    (hb : h P.b = if n = (R P.y).val then 1 else 0)
    (hc : h P.c = 1) (hd : ∀ e ∉ P.B, h e = 0) : P.G.Valid h F := by
  obtain ⟨hr,h₁,h₂⟩ := mem_words_iff.mp hw
  change (R P.y).val = (R P.x).val + 1 at h₁
  change (R P.z).val = (R P.y).val + 1 at h₂
  have ho := hr.first
  have ht : (R P.t).val + 1 = 4 := hr.last
  let p : V → ℝ := fun v => if n < (R v).val then 1 else 0
  have he (e : E) (he : e ∈ P.B) : h e + P.G.grad p e = 0 := by
    simp only [B,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [Network.grad,P.sa,P.da,ha]
      unfold p
      split_ifs <;> first | omega | norm_num
    · rw [Network.grad,P.sb,P.db,hb]
      unfold p
      split_ifs <;> first | omega | norm_num
    · rw [Network.grad,P.sc,P.dc,hc]
      unfold p
      split_ifs <;> first | omega | norm_num
  refine ⟨p,fun e => ?_,fun e hf => ?_⟩
  · by_cases he' : e ∈ P.B
    · exact (he e he').ge
    have hm := hr.mono e he'
    rw [hd e he',zero_add,Network.grad,sub_nonneg]
    unfold p
    split_ifs <;> first | omega | norm_num
  · by_cases he' : e ∈ P.B
    · exact he e he'
    simp only [p,hd e he',Network.grad,hr.tight e (mem_sdiff.mpr ⟨hf,he'⟩),sub_self,zero_add]


/-- The three support directions are valid on every feasible face containing
the distinguished edges. -/
theorem valid_supports (hb : P.Bounds) (hB : P.B ⊆ F) (hv : P.G.Valid P.base F) :
    P.G.Valid P.first F ∧ P.G.Valid P.second F ∧ P.G.Valid P.outer F := by
  obtain ⟨R,hw⟩ := words_zero_nonempty hb hB hv
  obtain ⟨_,h₁,h₂⟩ := mem_words_iff.mp hw
  change (R P.y).val = (R P.x).val + 1 at h₁
  change (R P.z).val = (R P.y).val + 1 at h₂
  have h₃ : (R P.z).val < 4 := (R P.z).isLt
  have hxy : (R P.x).val ≠ (R P.y).val := by omega
  refine ⟨valid_cut hw (R P.x).val (by omega) _ ?_ ?_ ?_ ?_,
    valid_cut hw (R P.y).val (by omega) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [first]
  · simp [first,P.ab.symm,P.bc,hxy]
  · simp [first]
  · intro e he
    simp [B] at he
    simp [first,he.1,he.2.2]
  · simp [second,P.ab,P.ac,hxy.symm]
  · simp [second]
  · simp [second]
  · intro e he
    simp [B] at he
    simp [second,he.2.1,he.2.2]
  · let n : ℕ := if (R P.x).val = 0 then 2 else 0
    have hn : n < 3 := by unfold n; split <;> omega
    have hx : n ≠ (R P.x).val := by unfold n; split <;> omega
    have hy : n ≠ (R P.y).val := by unfold n; split <;> omega
    refine valid_cut hw n hn _ ?_ ?_ ?_ ?_
    · simp [outer,P.ac,hx]
    · simp [outer,P.bc,hy]
    · simp [outer]
    · intro e he
      simp [B] at he
      simp [outer,he.2.2]


theorem valid_first (hb : P.Bounds) (hB : P.B ⊆ F) (hv : P.G.Valid P.base F) :
    P.G.Valid P.first F := (valid_supports hb hB hv).1

theorem valid_second (hb : P.Bounds) (hB : P.B ⊆ F) (hv : P.G.Valid P.base F) :
    P.G.Valid P.second F := (valid_supports hb hB hv).2.1

theorem valid_outer (hb : P.Bounds) (hB : P.B ⊆ F) (hv : P.G.Valid P.base F) :
    P.G.Valid P.outer F := (valid_supports hb hB hv).2.2

/-- On a flat face the normalized rank word is unique. -/
theorem words_zero_unique (hb : P.G.Bounded) (hf : P.G.Flat F)
    {R S : V → Fin 4} (hr : R ∈ P.words F 0 0 0) (hs : S ∈ P.words F 0 0 0) : R = S := by
  obtain ⟨hr,h₁,h₂⟩ := mem_words_iff.mp hr
  obtain ⟨hs,h₃,h₄⟩ := mem_words_iff.mp hs
  let p : V → ℝ := fun v => (R v).val - ((S v).val : ℝ)
  have ho : p P.o = 0 := by simp [p,hr.first,hs.first]
  have hfree : P.G.Free F p := by
    intro e he
    by_cases h : e ∈ P.B
    · simp only [B,mem_insert,mem_singleton] at h
      rw [Network.grad,sub_eq_zero]
      rcases h with rfl|rfl|rfl
      · simp [p,P.sa,P.da,h₁,h₃]
      · simp [p,P.sb,P.db,h₂,h₄]
      · have ht : (R P.t).val = (S P.t).val := Nat.add_right_cancel (hr.last.trans hs.last.symm)
        simp [P.sc,P.dc,ho,p,ht]
    · have h' := mem_sdiff.mpr ⟨he,h⟩
      simp only [Network.grad,p,hr.tight e h',hs.tight e h',sub_self]
  funext v
  have h := (hb p (fun e => (hf p hfree e).ge) v P.o).trans ho
  exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp h))

/-- The initial count of the degree recurrence. -/
theorem card_words_zero (hb : P.Bounds) (hB : P.B ⊆ F) (hv : P.G.Valid P.base F)
    (hd : P.G.Bounded) (hs : P.G.Simple h) (hf : P.G.Valid h F)
    (hc : F.card+1 = Fintype.card V) : (#(P.words F 0 0 0) : ℝ) = 1 := by
  obtain ⟨R,hR⟩ := words_zero_nonempty hb hB hv
  have he : P.words F 0 0 0 = {R} := by
    ext S
    rw [mem_singleton]
    exact ⟨fun hS => words_zero_unique hd (hs.flat hf hc) hS hR,by rintro rfl; exact hR⟩
  simp [he]

end TopComb.PosetSorting.GapModel
