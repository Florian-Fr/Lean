module

public import TopComb.Corridor.Alignment
public import TopComb.Corridor.Height
import Mathlib.Data.Fintype.Prod

/-! # A modular construction of long corridors, arXiv:1603.06238 -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset

variable {V : Type} [DecidableEq V] {d q m : ℕ}

/-- The `d` letters starting at `t`. -/
def window (v : ℕ → V) (d t : ℕ) := (range d).image fun i => v (t+i)

private theorem windows (hd : 2 ≤ d) (hq : 0 < q) (p : ℕ → ℕ)
    (hp : ∀ i < d+2, q ≤ p i ∧ (d+2).Coprime (p i))
    (hc : ∀ i < d+2, ∀ j < d+2, i ≠ j → (p i).Coprime (p j))
    (v : ℕ → V) (hv : ∀ i j, v i = v j →
      i ≡ j [MOD d+2] ∧ i ≡ j [MOD p (i % (d+2))]) :
    Path (window v d) d (2*q^(d-1)) := by
  have inj (t i j) (hi : i ≤ d) (hj : j ≤ d) (he : v (t+i) = v (t+j)) : i = j :=
    offset (by omega) (by omega) (hv _ _ he).1
  have sz (t) : #(window v d t) = d := by
    rw [window, card_image_of_injOn, card_range]
    exact fun i hi j hj => inj t i j (mem_range.mp hi).le (mem_range.mp hj).le
  refine ⟨fun i _ => sz i, fun i _ => ?_, fun i j hij hj he => ?_⟩
  · have hm : v i ∈ window v d i := mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    constructor
    · intro he
      obtain ⟨b,hb,heq⟩ := mem_image.mp (he ▸ hm : v i ∈ window v d (i+1))
      have := inj i (1+b) 0 (by have := mem_range.mp hb; omega) (by omega)
        (by rw [← add_assoc]; exact heq)
      omega
    · apply touch_of_subset hm ((sz i).trans (sz _).symm)
      intro x hx
      obtain ⟨hxi,hm⟩ := mem_erase.mp hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
      have hp : a ≠ 0 := fun he => hxi (by rw [he,add_zero])
      exact mem_image.mpr ⟨a-1,mem_range.mpr (by have := mem_range.mp ha; omega),
        congrArg v (by omega)⟩
  · obtain ⟨x,hx,y,_,he⟩ := he
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    apply separate hd hq p hp hc hij hj k (mem_range.mp hk)
    intro a ha hn
    have ht : v (i+a) ∈ (window v d i).erase (v (i+k)) :=
      mem_erase.mpr ⟨fun h => hn (inj i a k ha.le (mem_range.mp hk).le h),
        mem_image.mpr ⟨a,mem_range.mpr ha,rfl⟩⟩
    rw [he] at ht
    obtain ⟨b,hb,heq⟩ := mem_image.mp (mem_of_mem_erase ht)
    exact ⟨b,mem_range.mp hb,hv _ _ heq.symm⟩

/-- The windows have diameter at least `m^(d-1)` for an unbounded set of
alphabet sizes `m` per color. -/
theorem long_path (hd : 2 ≤ d) (n : ℕ) :
    ∃ m > n, m = (n + 2*(d-1) + 2) * ((d+2)*(d+2).factorial) ∧
      ∃ (L : ℕ) (F : ℕ → Finset (Fin (d+2) × Fin m)), m^(d-1) ≤ L ∧ Path F d L := by
  obtain ⟨m,q,p,hm,heq,hq,hle,hp,hc⟩ := periods (by omega : 0 < d+2) (d-1) n
  have ht (i : ℕ) := hp _ (Nat.mod_lt i (by omega : 0 < d+2))
  let v (i : ℕ) : Fin (d+2) × Fin m :=
    (⟨i % (d+2),Nat.mod_lt i (by omega)⟩,
      ⟨i % p (i % (d+2)),(Nat.mod_lt i (hq.trans_le (ht i).1)).trans_le (ht i).2.1⟩)
  refine ⟨m,hm,heq,_,_,hle,windows hd hq p (fun i hi => ⟨(hp i hi).1,(hp i hi).2.2⟩) hc v ?_⟩
  intro i j h
  have he : i % (d+2) = j % (d+2) := congrArg (fun z => z.1.val) h
  have hh : i % p (i % (d+2)) = j % p (j % (d+2)) := congrArg (fun z => z.2.val) h
  exact ⟨he, by rw [← he] at hh; exact hh⟩

/-- **Theorem 1.2** of arXiv:1603.06238. The inequality holds without the
additive loss of three in positive dimensions. -/
theorem pure_diameter (hd : 2 ≤ d) (n : ℕ) :
    ∃ m > n, ∃ K : Set (Finset (Fin (d+2) × Fin m)),
      Pure K d ∧ (dual K).Connected ∧ ((d+2)*m)^(d-1) ≤ (d+2)^(d-1) * (dual K).diam := by
  obtain ⟨m,hm,_,_,_,hle,h⟩ := long_path hd n
  obtain ⟨K,hK,hc,hb⟩ := realization h hd
  exact ⟨m,hm,K,hK,hc,by rw [mul_pow]; exact Nat.mul_le_mul_left _ (hle.trans hb)⟩

end TopComb.Corridor
