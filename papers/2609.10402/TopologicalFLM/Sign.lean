module

public import TopologicalFLM.Rank

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Sign
open Signed
variable {I J H : Type*} (A : I → J → ℝ)

/-- Entries 1 and −1 specify the sign. All other entries stand for a star. -/
def val (b : J → ℝ) : Label J → ℝ := Sum.elim b (fun j => -b j)
theorem val_flip (b : J → ℝ) (x : Label J) : val b (flip J x) = -val b x := by cases x <;> simp [val]

def hit (a : Label I) (x : Label J) := val (fun j => val (fun i => A i j) a) x = 1

theorem hit_flip (a : Label I) (x : Label J) : hit A (flip I a) (flip J x) ↔ hit A a x := by
  rcases a with a|a <;> rcases x with x|x <;> simp [hit,val]

def pair (x y : Label J) := ∃ a, hit A a x ∧ hit A a y

def graph : FlagComplex.Data (Label J) where
  R := pair A
  s := flip J
  ss := twice
  symm := fun _ _ ⟨a,h,h'⟩ => ⟨a,h',h⟩
  swap := by
    have step (u v : Label J) (h : pair A u v) : pair A (flip J u) (flip J v) := by
      obtain ⟨a,b,c⟩ := h
      exact ⟨flip I a,(hit_flip A _ _).mpr b,(hit_flip A _ _).mpr c⟩
    intro x y
    constructor <;> intro h <;> simpa only [twice] using step _ _ h
  noPair := by
    rintro x ⟨a,h,h'⟩
    unfold hit at h h'
    rw [val_flip,h] at h'
    linarith

def Shattered (T : Finset J) := ∀ s : J → Bool, ∃ a, ∀ j ∈ T, A a j = if s j then 1 else -1

/-- Pairwise shattering by the rows and their negatives. The two relative sign
patterns generate all four patterns by simultaneous negation. -/
def PairShattered (T : Finset J) := (∀ i ∈ T, ∃ a, hit A a (.inl i)) ∧
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → pair A (.inl i) (.inl j) ∧ pair A (.inl i) (.inr j)

variable [Fintype J]
def dimension (P : Finset J → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).sup Finset.card
theorem dim_le {P : Finset J → Prop} {C : Finset J} (h : P C) : C.card ≤ dimension P := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
theorem dim_attained {P : Finset J → Prop} (h : ∃ C, P C) : ∃ C, P C ∧ C.card = dimension P := by
  classical
  obtain ⟨a,ha⟩ := h
  obtain ⟨C,hC,hm⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card ⟨a,by simp [ha]⟩
  exact ⟨C,(Finset.mem_filter.mp hC).2,le_antisymm (dim_le (Finset.mem_filter.mp hC).2) (Finset.sup_le hm)⟩
theorem dim_card (P : Finset J → Prop) : dimension P ≤ Fintype.card J := by
  classical
  exact Finset.sup_le (fun C _ => Finset.card_le_univ C)
abbrev vc := dimension (Shattered A)
abbrev d2 := dimension (PairShattered A)

/-- Standard barycentric realization, including the all-star (empty) case. -/
def positive (p : Label J → ℝ) := ∃ a, ∀ x, p x ≠ 0 → val (A a) x = 1
def points : Set (Label J → ℝ) :=
  {p | p ∈ simplex (Label J) ∧ ∃ a, ∀ x, p x ≠ 0 → hit A a x}
def neg (p : points A) : points A := by
  refine ⟨p.val ∘ flip J, ⟨fun i => p.property.1.1 _,(Equiv.sum_comp _ p.val).trans p.property.1.2⟩,?_⟩
  obtain ⟨a,ha⟩ := p.property.2
  exact ⟨flip I a,fun x hx => by simpa only [twice] using (hit_flip A a (flip J x)).mpr (ha _ hx)⟩

variable [Nonempty J]

/-- A family of bounded total predictors that achieves margin ρ on any distribution
on the signed support of an original row controls the index of its sign complex. -/
theorem predictor_bound [Fintype H] [Nonempty H] (b : H → J → ℝ) (hb : ∀ i j, |b i j| ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (predict : ∀ p ∈ simplex (Label J), positive A p → ∃ i, ρ ≤ ∑ x, val (b i) x * p x) :
    index (neg A) ≤ ↑(4*Real.log (2*(Fintype.card J : ℝ))*Real.log (2*(Fintype.card H : ℝ))/ρ^2 : ℝ) := by
  let B := doubled b hb
  have mem (p : points A) : p.val ∈ B.region ρ := by
    obtain ⟨a,ha⟩ := p.property.2
    refine ⟨p.property.1,?_⟩
    rcases a with a|a
    · obtain ⟨i,hi⟩ := predict p.val p.property.1 ⟨a,ha⟩
      exact ⟨.inl i,hi⟩
    · have hp : positive A (neg A p).val := ⟨a,fun x hx => (hit_flip A (.inl a) x).mp (ha _ hx)⟩
      obtain ⟨i,hi⟩ := predict _ (neg A p).property.1 hp
      change ρ ≤ row B.B (p.val ∘ B.s) (.inl i) at hi
      rw [B.row_swap,← B.row_neg] at hi
      exact ⟨_,hi⟩
  let f : C(points A,B.region ρ) := ⟨fun x => ⟨x.val,mem x⟩,continuous_subtype_val.subtype_mk _⟩
  have h := (simplexEstimate inferInstance inferInstance B ρ hρ hρ').pullback (τ := neg A) f (fun x => Subtype.ext rfl)
  apply h.index_le
  unfold targetDim
  rw [Fintype.card_sum,Fintype.card_sum,← two_mul,← two_mul]
  refine (Nat.floor_le (by positivity)).trans_eq ?_
  push_cast
  rfl

theorem exact_predictor_bound [Fintype H] [Nonempty H] (b : H → J → ℝ) (hb : ∀ i j, |b i j| ≤ 1)
    (he : ∀ a, ∃ i, ∀ x, val (A a) x = 1 → val (b i) x = 1) :
    index (neg A) ≤ ↑(4*Real.log (2*(Fintype.card J : ℝ))*Real.log (2*(Fintype.card H : ℝ)) : ℝ) := by
  have h := predictor_bound A b hb (ρ := 1) zero_lt_one le_rfl (by
    rintro p hp ⟨a,ha⟩
    obtain ⟨i,hi⟩ := he a
    refine ⟨i,?_⟩
    refine hp.2.ge.trans_eq ?_
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : p x = 0
    · simp [h]
    · rw [hi _ (ha x h),one_mul])
  simpa using h

theorem row_bound [Fintype I] [Nonempty I] :
    index (neg A) ≤ ↑(4*Real.log (2*(Fintype.card J : ℝ))*Real.log (2*(Fintype.card I : ℝ)) : ℝ) := by
  classical
  let b := fun i j => if A i j = 1 then (1 : ℝ) else -1
  refine exact_predictor_bound A b (by intros; unfold b; split_ifs <;> norm_num) ?_
  intro a; refine ⟨a,?_⟩
  rintro (x|x) hx
  · change A a x = 1 at hx
    simp [val,b,hx]
  · change -A a x = 1 at hx
    have hn : A a x ≠ 1 := by linarith
    simp [val,b,hn]
end Sign

end TopologicalFLM
