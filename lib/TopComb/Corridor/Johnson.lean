module

public import TopComb.Corridor.Double
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Corridors on all sufficiently large vertex sets -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset

variable {V W : Type} [DecidableEq V] [DecidableEq W] {d L : ℕ}

theorem Path.map {F : ℕ → Finset V} (h : Path F d L) (e : V ↪ W) :
    Path (fun i => (F i).map e) d L := by
  refine ⟨fun i hi => (card_map ..).trans (h.size i hi),fun i hi => ?_,?_⟩
  · obtain ⟨hn,x,hx,y,hy,he⟩ := h.step i hi
    exact ⟨fun h => hn (map_injective e h),e x,mem_map.mpr ⟨_,hx,rfl⟩,e y,mem_map.mpr ⟨_,hy,rfl⟩,
      by rw [← map_erase,← map_erase,he]⟩
  · rintro i j hij hj ⟨x,hx,y,hy,he⟩
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    rw [← map_erase,← map_erase] at he
    exact h.far i j hij hj ⟨a,ha,b,hb,map_injective e he⟩

/-- **Remark 1.3** of arXiv:1603.06238. For all sufficiently large `n` the
length bound holds with an extra factor of `2^(d-1)` in the denominator. -/
theorem all_large (hd : 2 ≤ d) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (l : ℕ) (F : ℕ → Finset (Fin n)), Path F d l ∧
      n^(d-1) ≤ (2*(d+2))^(d-1) * l := by
  let H := (d+2)*(d+2).factorial
  let k := 2*(d-1)+2
  let M := H*(d+2)
  have hM : 0 < M := by unfold M H; positivity
  refine ⟨k*M,fun n hn => ?_⟩
  have hk : k ≤ n/M := (Nat.le_div_iff_mul_le hM).mpr hn
  obtain ⟨m,_,hm,l,F,hl,h⟩ := long_path hd (n/M-k)
  have he : (d+2)*m = n/M*M := by
    rw [hm,add_assoc (n/M-k),Nat.sub_add_cancel hk]
    unfold M H
    ring
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (d+2) × Fin m) (β := Fin n)
    (by simpa [Fintype.card_prod, he] using Nat.div_mul_le_self n M)
  have hle : n ≤ 2*(d+2)*m := by
    rw [mul_assoc,he]
    have hx := Nat.mul_le_mul_right M (show 1 ≤ n/M by unfold k at hk; omega)
    have := Nat.lt_div_mul_add (a := n) hM
    omega
  refine ⟨l,_,h.map e,?_⟩
  exact (Nat.pow_le_pow_left hle _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hl)

/-- A dimension-dependent estimate using the central binomial coefficient. -/
theorem factor (hd : 2 ≤ d) : (2*(d+2))^(d-1) ≤ 16^d * d.factorial := by
  have h := (2*d).pow_sub_le_descFactorial d
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have hx : d^d ≤ d.factorial * 4^d := by
    apply (Nat.pow_le_pow_left (by omega : d ≤ 2*d+1-d) d).trans
    refine h.trans (Nat.mul_le_mul_left _ ?_)
    simpa [pow_mul] using Nat.choose_le_two_pow (2*d) d
  calc
    _ ≤ (4*d)^d := (Nat.pow_le_pow_left (by omega : 2*(d+2) ≤ 4*d) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ 4^d * (d.factorial * 4^d) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hx
    _ = _ := by rw [show 16 = 4*4 by decide,mul_pow]; ring

/-- The Johnson graph formulation of Theorem 1.2. An induced path visits
at least a fraction `1/(16^d n)` of the vertices of `J(n,d)`. -/
theorem johnson (hd : 2 ≤ d) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (l : ℕ) (F : ℕ → Finset (Fin n)), Path F d l ∧
      n.choose d ≤ 16^d * n * (l+1) := by
  obtain ⟨N,hN⟩ := all_large hd
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨l,F,h,hl⟩ := hN n hn
  refine ⟨l,F,h,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos d)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have ht := (factor hd)
  calc
    _ ≤ n^d := Nat.descFactorial_le_pow n d
    _ = n^(d-1) * n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    _ ≤ (16^d * d.factorial) * (l+1) * n :=
      Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul ht (Nat.le_succ _)))
    _ = _ := by ring

end TopComb.Corridor
