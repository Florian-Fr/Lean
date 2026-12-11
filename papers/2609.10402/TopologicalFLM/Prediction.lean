module

public import TopologicalFLM.OneInclusion
public import TopologicalFLM.Resample

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Sign
open TopComb

open OneInclusion Function
variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] [DecidableEq T]
variable (A : I → J → ℝ) (q : I → ℝ)
def Total (A : I → J → ℝ) := ∀ i j, A i j = 1 ∨ A i j = -1
def pat (w : T → J) (a : I) := univ.filter (fun i => A a (w i) = 1)
omit [Fintype I] [Fintype J] [DecidableEq T] in
theorem pat_eq (ht : Total A) (w : T → J) (a : I) (i : T) : A a (w i) = code (pat A w a) i := by
  rcases ht a (w i) with h|h <;> norm_num [code,pat,h]
omit [Fintype I] [Fintype J] [DecidableEq T] in
theorem pat_mem (ht : Total A) (w : T → J) (a : I) : pat A w a ∈ patterns A w :=
  (mem_patterns A).mpr ⟨a,pat_eq A ht w a⟩

def wt (w : T → J) (z : Finset T) := ∑ a, if pat A w a = z then q a else 0
omit [Fintype J] in
theorem collect (w : T → J) (f : Finset T → ℝ) :
    ∑ z ∈ (univ : Finset T).powerset, wt A q w z * f z = ∑ a, q a * f (pat A w a) := by
  classical
  simp_rw [wt,sum_mul,ite_mul,zero_mul]; rw [sum_comm]; simp

theorem edge_cost (ht : Total A) (hq : q ∈ simplex I) (w : T → J) :
    ∑ i, edge univ (wt A q w) i ≤ (vc A : ℝ) := by
  classical
  have hw z : 0 ≤ wt A q w z := sum_nonneg fun a _ => by split_ifs <;> simp [hq.1]
  have hs : ∑ z ∈ (univ : Finset T).powerset, wt A q w z = 1 := by
    simpa [hq.2] using collect A q w (fun _ => 1)
  rw [← mul_one (vc A : ℝ),← hs]
  refine weighted_edges _ _ _ hw (fun u _ h => Nat.cast_le.mpr (le_trans ?_ (patterns_vc A w)))
  apply Finset.le_sup (f := card)
  apply mem_shatterer.mpr
  intro v hv
  obtain ⟨z,_,hp,he⟩ := h v hv
  refine ⟨z,?_,he⟩
  by_contra hn
  have ne (a : I) : pat A w a ≠ z := fun eq => hn (eq ▸ pat_mem A ht w a)
  simp [wt,ne] at hp

def forecast (w : T → J) (i : T) (z : Finset T) (x : J) : ℝ :=
  if wt A q (update w i x) (z.erase i) ≤ wt A q (update w i x) (insert i (z.erase i)) then 1 else -1

def loss (w : T → J) (i : T) (x : J) :=
  ∑ a, q a * (A a x - forecast A q w i (pat A w a) x)^2

omit [Fintype J] in
theorem loss_update (w : T → J) (i : T) (x : J) :
    loss A q (update w i x) i (w i) = loss A q w i (w i) := by
  have he (a : I) : (pat A (update w i x) a).erase i = (pat A w a).erase i := by
    ext j; by_cases hn : j = i <;> simp [pat,hn]
  simp [loss,forecast,he]

omit [Fintype J] in
theorem loss_eq (ht : Total A) (w : T → J) (i : T) :
    loss A q w i (w i) = 4 * edge univ (wt A q w) i := by
  classical
  let f z := (code z i - forecast A q w i z (w i))^2
  have he : loss A q w i (w i) = ∑ a, q a * f (pat A w a) := by
    unfold loss; simp_rw [pat_eq A ht w _ i]; rfl
  rw [he,← collect]
  let s := (univ : Finset T).erase i
  have hs : insert i s = univ := insert_erase (mem_univ i)
  change (∑ z ∈ (univ : Finset T).powerset, wt A q w z * f z) =
    4 * ∑ z ∈ s.powerset, min (wt A q w z) (wt A q w (insert i z))
  rw [← hs,sum_powerset_insert (show i ∉ s by simp [s]),← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have hn : i ∉ z := fun h => (show i ∉ s by simp [s]) (mem_powerset.mp hz h)
  by_cases hh : wt A q w z ≤ wt A q w (insert i z)
  · norm_num [f,forecast,code,hn,hh,min_eq_left hh,mul_comm]
  · norm_num [f,forecast,code,hn,hh,min_eq_right (le_of_not_ge hh),mul_comm]

/-- Average squared error of a prediction depending on the sampled pattern. -/
theorem approximation [Nonempty J] {k : ℕ} (hk : 0 < k) (ht : Total A) (hq : q ∈ simplex I)
    (p : J → ℝ) (hp : p ∈ simplex J) :
    ∃ (w : Fin k → J) (b : Finset (Fin k) → J → ℝ),
      ∑ j, (∑ a, q a * (A a j - b (pat A w a) j)^2)*p j ≤ 4*(vc A : ℝ)/k := by
  have : NeZero k := ⟨hk.ne'⟩
  let a := 4*(vc A : ℝ)/(k : ℝ)
  obtain ⟨w,i,hi⟩ := Sample.good_predictor hp (fun (w : Fin k → J) i x => -loss A q w i x) (-a)
    (fun w i x => congrArg Neg.neg (loss_update A q w i x)) (by
      intro w _
      have h := edge_cost A q ht hq w
      have eq : (k : ℝ)*a = 4*(vc A : ℝ) := by unfold a; field_simp
      simp_rw [loss_eq A q ht,sum_neg_distrib,← mul_sum,Fintype.card_fin]
      linarith)
  refine ⟨w,forecast A q w i,?_⟩
  simp only [neg_mul,sum_neg_distrib,neg_le_neg_iff] at hi
  exact hi
end TopologicalFLM.Sign
