module

public import TopologicalFLM.CographFamilies
public import TopologicalFLM.ExchangeTriangulation

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Exchange
open Finset
variable {α : Type*} [DecidableEq α]

def all (s : Finset α) : Tile s := ⟨s.powerset,by simp,by simp,by simp,
  fun _ ha _ hb => mem_powerset.mpr (hb.trans (mem_powerset.mp ha))⟩
def initial (s : Finset α) : Grid s := ⟨all s,all s,by
  rintro a ha b hb _ ⟨i,hi⟩ _
  exact .inl ⟨i,hi,mem_powerset.mpr (Finset.insert_subset (mem_powerset.mp hb hi) (mem_powerset.mp ha))⟩⟩
def Has (α : Type*) [DecidableEq α] (n c i : ℕ) := ∀ s : Finset α, s.card ≤ n →
  ∃ X : Grid s, X.C.sets.card ≤ c ∧ X.I.sets.card ≤ i
variable {n c i : ℕ}

theorem Has.flip (h : Has α n c i) : Has α n i c := by
  intro s hs
  obtain ⟨X,hc,hi⟩ := h s hs
  exact ⟨X.flip,hi,hc⟩

theorem Has.add (h : Has α n c i) : Has α (2*n) (2*c) (i*i) := by
  intro s hs
  obtain ⟨t,ht,he⟩ := Finset.exists_subset_card_eq (min_le_right n s.card)
  have h₁ : t.card ≤ n := by omega
  have h₂ : (s \ t).card ≤ n := by rw [Finset.card_sdiff_of_subset ht]; omega
  obtain ⟨X,hc,hi⟩ := h t h₁
  obtain ⟨Y,hc',hi'⟩ := h _ h₂
  have eq : t ∪ (s \ t) = s := Finset.union_sdiff_of_subset ht
  rw [← eq]
  exact ⟨X.add Y,(Finset.card_union_le _ _).trans (by change X.C.sets.card + Y.C.sets.card ≤ 2*c; omega),
    (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul hi hi')⟩

theorem Has.round (h : Has α n c i) : Has α (4*n) ((2*c)*(2*c)) (2*(i*i)) := by
  simpa only [← mul_assoc,show 2*2 = 4 from rfl] using h.add.flip.add.flip

theorem counts (k : ℕ) : ∃ c i, Has α (4^k) c i ∧ 4*c ≤ 2^(3*2^k) ∧ 2*i ≤ 2^(2*2^k) := by
  induction k with
  | zero =>
    refine ⟨2,2,?_,by norm_num,by norm_num⟩
    intro s hs
    have hh : s.powerset.card ≤ 2 := by
      rw [card_powerset]
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) hs
    exact ⟨initial s,hh,hh⟩
  | succ k ih =>
    obtain ⟨c,i,h,hc,hi⟩ := ih
    have sq (a : ℕ) : 2^(a*2^(k+1)) = 2^(a*2^k) * 2^(a*2^k) := by
      rw [← pow_add,pow_succ]; congr 1; ring
    rw [sq,sq,pow_succ']
    refine ⟨_,_,h.round,?_,?_⟩
    · calc
        _ = 4*c*(4*c) := by ring
        _ ≤ _ := Nat.mul_le_mul hc hc
    calc
      _ = 2*i*(2*i) := by ring
      _ ≤ _ := Nat.mul_le_mul hi hi

theorem family_count [Fintype α] (k : ℕ) (h : Fintype.card α ≤ 4^k) :
    ∃ F : Family α, F.sets.card ≤ 2^(5*2^k) := by
  obtain ⟨c,i,hh,hc,hi⟩ := counts (α := α) k
  obtain ⟨X,hc',hi'⟩ := hh Finset.univ h
  refine ⟨X.family,?_⟩
  calc
    _ ≤ X.tile.sets.card := Finset.card_erase_le
    _ ≤ X.C.sets.card * X.I.sets.card := Finset.card_image₂_le _ _ _
    _ ≤ 2^(3*2^k) * 2^(2*2^k) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [← pow_add]; congr 1; ring

theorem scale_choice (n : ℕ) (hn : n ≠ 0) : ∃ k : ℕ, n ≤ 4^k ∧ ((2^k : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
  let l := Nat.log 4 n
  refine ⟨l+1,(Nat.lt_pow_succ_log_self (by decide) _).le,?_⟩
  have h : (2^l : ℕ)^2 ≤ n := by
    rw [pow_two,← mul_pow]
    exact Nat.pow_log_le_self 4 hn
  have h' : ((2^l : ℕ) : ℝ)^2 ≤ n := by exact_mod_cast h
  have he := Real.sq_sqrt (show (0 : ℝ) ≤ n from Nat.cast_nonneg _)
  have hs := Real.sqrt_nonneg n
  have hh : ((2^l : ℕ) : ℝ) ≤ Real.sqrt n := by nlinarith
  rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem small [Fintype α] [Nonempty α] :
    ∃ F : Family α, (F.sets.card : ℝ) ≤ (2 : ℝ) ^ (10 * Real.sqrt (Fintype.card α)) := by
  obtain ⟨k,h,he⟩ := scale_choice (Fintype.card α) (Fintype.card_ne_zero)
  obtain ⟨F,hh⟩ := family_count k h
  refine ⟨F,?_⟩
  calc
    _ ≤ (2 : ℝ) ^ (5*2^k : ℕ) := by exact_mod_cast hh
    _ = (2 : ℝ) ^ ((5*2^k : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [Nat.cast_mul,Nat.cast_ofNat]; linarith)

end Exchange

/-- Theorem 5. Existence of a finite abstract simplicial triangulation with the stated bound. -/
theorem projective_triangulation_upper (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (K : AbstractSimplicialComplex V),
      Nonempty (K.Realization ≃ₜ TauCeti.RealProjectiveSpace d) ∧
      (Nat.card V : ℝ) ≤ (2 : ℝ) ^ (10 * Real.sqrt ((d : ℝ) + 1)) := by
  obtain ⟨F,hh⟩ := Exchange.small (α := Fin (d+1))
  exact ⟨F.V,inferInstance,F.complex,F.triangulation,by simpa [Nat.card_eq_fintype_card] using hh⟩

end TopologicalFLM
