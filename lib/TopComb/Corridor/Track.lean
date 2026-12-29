module

public import TopComb.Corridor.Dual

/-! # Entrance and exit ridges of a corridor, arXiv:1603.06238, §3 -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset

variable {V : Type} [DecidableEq V] {d L : ℕ} {F : ℕ → Finset V}

/-- A ridge in two different facets of equal size is unique. -/
theorem common {A B R S : Finset V} (hne : A ≠ B) (hc : #A = #B)
    (ha : R ⊆ A) (hb : R ⊆ B) (hr : #R + 1 = #A) (hs : S ⊆ A) (ht : S ⊆ B) (he : #S = #R) :
    S = R := by
  obtain ⟨x,hx,heq⟩ := exists_eq_insert_iff.mpr ⟨ha,hr⟩
  have hn : x ∉ B := fun h => hne (eq_of_subset_of_card_le
    (heq ▸ insert_subset h hb) hc.ge)
  apply eq_of_subset_of_card_le _ he.ge
  intro y hy
  have := hs hy
  rw [← heq] at this
  exact (mem_insert.mp this).resolve_left fun h => hn (h ▸ ht hy)

theorem Path.inj (h : Path F d L) (hd : 0 < d) {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L)
    (he : F i = F j) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi he.symm (by omega)).symm
  by_contra hn
  by_cases h' : i+1 = j
  · subst j; exact (h.step i (by omega)).1 he
  obtain ⟨x,hx⟩ := card_pos.mp ((h.size i hi).symm ▸ hd : 0 < #(F i))
  exact h.far i j (by omega) hj (by rw [← he]; exact ⟨x,hx,x,hx,rfl⟩)

theorem Path.next (h : Path F d L) {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L)
    (hne : i ≠ j) (ht : Touch (F i) (F j)) : i+1 = j ∨ j+1 = i := by
  have h₁ := mt (fun e => h.far i j e hj) (not_not.mpr ht)
  have h₂ := mt (fun e => h.far j i e hi) (not_not.mpr ht.symm)
  omega

/-- Entrance and exit vertices. Deleting either one gives its corresponding ridge. -/
structure Gates (F : ℕ → Finset V) (L : ℕ) (a b : ℕ → V) : Prop where
  first : ∀ i ≤ L, a i ∈ F i
  last : ∀ i ≤ L, b i ∈ F i
  ne : ∀ i ≤ L, a i ≠ b i
  link : ∀ i < L, (F i).erase (b i) = (F (i+1)).erase (a (i+1))

theorem Path.gates (h : Path F d L) (hd : 2 ≤ d) : ∃ a b, Gates F L a b := by
  obtain ⟨w,_⟩ := card_pos.mp (show 0 < #(F 0) by rw [h.size _ (by omega)]; omega)
  have hpair (i) : ∃ x y : V, i < L →
      x ∈ F i ∧ y ∈ F (i+1) ∧ (F i).erase x = (F (i+1)).erase y := by
    by_cases hi : i < L
    · obtain ⟨x,hx,y,hy,he⟩ := (h.step i hi).2
      exact ⟨x,y,fun _ => ⟨hx,hy,he⟩⟩
    exact ⟨w,w,fun ht => (hi ht).elim⟩
  choose x y hp using hpair
  have hc (i) (hi : i ≤ L) : 1 < #(F i) := by rw [h.size i hi]; omega
  obtain ⟨p, h₀, hp'⟩ := exists_mem_ne (hc 0 (by omega)) (x 0)
  let a (i : ℕ) := if i = 0 then p else y (i-1)
  obtain ⟨q, hL, hq⟩ := exists_mem_ne (hc L le_rfl) (a L)
  let b (i : ℕ) := if i = L then q else x i
  have ha (i) (hi : i ≤ L) : a i ∈ F i := by
    cases i with
    | zero => exact h₀
    | succ i => simpa [a] using (hp i hi).2.1
  have hb (i) (hi : i ≤ L) : b i ∈ F i := by
    rcases hi.eq_or_lt with rfl|hl
    · simpa [b] using hL
    · simpa [b,hl.ne] using (hp i hl).1
  have he (i) (hi : i < L) : (F i).erase (b i) = (F (i+1)).erase (a (i+1)) := by
    simpa [b,a,hi.ne] using (hp i hi).2.2
  refine ⟨a,b,ha,hb,fun i hi => ?_,he⟩
  rcases hi.eq_or_lt with rfl|hl
  · simpa [b] using hq.symm
  cases i with
  | zero => simpa [a,b,hl.ne] using hp'
  | succ i =>
    intro hab
    exact h.far i (i+2) (by omega) hl ⟨_,hb i (by omega),_,ha _ hl,by
      rw [he i (by omega), hab, he (i+1) hl]⟩

end TopComb.Corridor
