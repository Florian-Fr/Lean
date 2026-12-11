module

public import TopologicalFLM.Patterns

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Sign
open Signed Finset Function
attribute [local instance] Classical.propDecidable
variable {I J : Type*} (A : I → J → ℝ) {k : ℕ}
def truth (x : Label J) : ℝ := val (fun _ => 1) x
def pool (w : Fin k → Label J) (t : ℕ) := (patterns A (base ∘ w)).filter
  (fun y => ∀ l : Fin k, l.val < t → code y l = truth (w l))
def vote (F : Finset (Finset (Fin k))) (i : Fin k) : ℝ :=
  if (F.filter (i ∈ ·)).card * 2 ≤ F.card then -1 else 1
def predict (w : Fin k → Label J) (i : Fin k) (j : J) : ℝ :=
  vote (pool A (update w i (.inl j)) i.val) i

theorem predict_bounded (w : Fin k → Label J) (i : Fin k) (j : J) : |predict A w i j| ≤ 1 := by
  unfold predict vote; split_ifs <;> norm_num

theorem predict_on (w : Fin k → Label J) (i : Fin k) :
    predict A w i (base (w i)) = vote (pool A w i.val) i := by
  let z := update w i (.inl (base (w i)))
  have h : base ∘ z = base ∘ w := by
    funext l; by_cases e : l = i <;> simp [z,e,base]
  have hh (y : Finset (Fin k)) :
      (∀ l : Fin k, l.val < i.val → code y l = truth (z l)) ↔
      (∀ l : Fin k, l.val < i.val → code y l = truth (w l)) := by
    have hl (l : Fin k) (he : l.val < i.val) : z l = w l := update_of_ne (by intro e; subst l; omega) _ _
    constructor <;> intro a l he <;> simpa only [hl l he] using a l he
  have he : pool A z i.val = pool A w i.val := by
    ext y
    simp only [pool,mem_filter,h,hh]
  exact congrArg (fun F => vote F i) he

theorem pool_succ (w : Fin k → Label J) (i : Fin k) :
    pool A w (i.val+1) = (pool A w i.val).filter (fun y => code y i = truth (w i)) := by
  ext y
  simp only [pool,mem_filter]
  constructor
  · exact fun h => ⟨⟨h.1,fun l hl => h.2 _ (by omega)⟩,h.2 _ (by omega)⟩
  · rintro ⟨⟨h,a⟩,b⟩
    refine ⟨h,fun l hl => ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with lt|eq
    · exact a _ lt
    · simpa only [Fin.ext eq] using b

theorem pool_nonempty (w : Fin k → Label J) (a : I) (ha : ∀ i, val (A a) (w i) = 1) (t : ℕ) :
    (pool A w t).Nonempty := by
  let y := Finset.univ.filter (fun i => truth (w i) = 1)
  have eq (i : Fin k) : code y i = truth (w i) := by
    simp only [code,y,mem_filter]
    cases w i <;> norm_num [truth,val]
  refine ⟨y,Finset.mem_filter.mpr ⟨(mem_patterns A).mpr ⟨a,fun i => ?_⟩,fun l _ => eq l⟩⟩
  rw [eq]
  specialize ha i
  cases h : w i <;> simp [h,truth,val] at * <;> linarith

theorem cost (w : Fin k → Label J) (i : Fin k) (hn : (pool A w (i.val+1)).Nonempty) :
    1 + 2*(Nat.log 2 (pool A w (i.val+1)).card : ℝ) ≤
      val (predict A w i) (w i) + 2*(Nat.log 2 (pool A w i.val).card : ℝ) := by
  let F := pool A w i.val
  let T := pool A w (i.val+1)
  let a := (F.filter (i ∈ ·)).card
  let b := (F.filter (i ∉ ·)).card
  have hs : a+b = F.card := card_filter_add_card_filter_not (i ∈ ·)
  have hsub : T.card ≤ F.card := by rw [show T = _ from pool_succ A w i]; exact card_filter_le _ _
  have hmono : (Nat.log 2 T.card : ℝ) ≤ Nat.log 2 F.card := Nat.cast_le.mpr (Nat.log_mono_right hsub)
  have half (h : T.card * 2 ≤ F.card) : (Nat.log 2 T.card : ℝ)+1 ≤ Nat.log 2 F.card := by
    have hh := Nat.log_mono_right (b := 2) h
    rw [Nat.log_mul_base (by decide) (card_ne_zero.mpr hn)] at hh
    exact_mod_cast hh
  change 1+2*(Nat.log 2 T.card : ℝ) ≤ _ + 2*(Nat.log 2 F.card : ℝ)
  have he := predict_on A w i
  change predict A w i (base (w i)) = (if a*2 ≤ F.card then -1 else 1) at he
  rcases e : w i with j|j
  · have ht : T.card = a := by
      dsimp [T,a,F]; rw [pool_succ, e]; congr 1
      ext y; by_cases h : i ∈ y <;> norm_num [code,h,val,truth]
    rw [e] at he; change predict A w i j = _ at he
    change _ ≤ predict A w i j + _
    rw [he]; split_ifs with h
    · linarith [half (by omega)]
    · linarith
  · have ht : T.card = b := by
      dsimp [T,b,F]; rw [pool_succ, e]; congr 1
      ext y; by_cases h : i ∈ y <;> norm_num [code,h,val,truth]
    rw [e] at he; change predict A w i j = _ at he
    change _ ≤ -predict A w i j + _
    rw [he]; split_ifs with h
    · linarith
    · linarith [half (by omega)]

theorem sample_score [Fintype J] {d : ℕ} (hd : 0 < d) (hv : vc A ≤ d)
    (w : Fin (32*d) → Label J) (a : I) (ha : ∀ i, val (A a) (w i) = 1) :
    ((32*d : ℕ) : ℝ)/2 ≤ ∑ i, val (predict A w i) (w i) := by
  let L := fun t => 2*(Nat.log 2 (pool A w t).card : ℝ)
  have he := sum_le_sum (s := Finset.univ) (fun i _ => cost A w i (pool_nonempty A w a ha _))
  change (∑ i : Fin (32*d), (1 + L (i.val+1))) ≤ ∑ i, (val (predict A w i) (w i) + L i.val) at he
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  have eq : L 0 + (∑ i : Fin (32*d), L (i.val+1)) = (∑ i : Fin (32*d), L i.val) + L (32*d) :=
    (Fin.sum_univ_succ (fun i : Fin (32*d+1) => L i.val)).symm.trans (Fin.sum_univ_castSucc _)
  have h0 : L 0 ≤ 2*(8*d : ℕ) := by
    have hh := Nat.log_mono_right (b := 2)
      (show (pool A w 0).card ≤ 2^(8*d) from (card_filter_le _ _).trans (patterns_small A hd hv _))
    rw [Nat.log_pow (by decide)] at hh
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num)
  have hn : 0 ≤ L (32*d) := by unfold L; positivity
  push_cast at *
  linarith
end Sign

end TopologicalFLM
