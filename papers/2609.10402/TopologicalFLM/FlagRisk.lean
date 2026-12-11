module

public import TopologicalFLM.Failure

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Neighborhood
open TopComb
open AbstractSimplicialComplex TauCeti.SetLike Topology
open scoped Classical
variable {I V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

variable (a b : Finset I → V) (q : V → ℝ)
/-- Total failure weight over all maximal chains obtained by successively deleting
one element. The labels on the chain are forced into the sampled set. -/
def risk : ℕ → Finset I → ℕ → Finset V → ℝ
  | 0,_,n,t => failure K q n t
  | m+1,s,n,t => ∑ i ∈ s, risk m (s.erase i) n (insert (a s) t)
theorem risk_nonneg (h : 0 ≤ q) (m s n t) : 0 ≤ risk K a q m s n t := by
  induction m generalizing s t with
  | zero => exact failure_nonneg K h _ _
  | succ m ih => exact sum_nonneg (fun _ _ => ih _ _)

theorem risk_mono {p : V → ℝ} (h : 0 ≤ p) (hh : p ≤ q) (m s n t) :
    risk K a p m s n t ≤ risk K a q m s n t := by
  induction m generalizing s t with
  | zero => exact failure_mono K h hh _ _
  | succ m ih => exact sum_le_sum (fun _ _ => ih _ _)

theorem risk_congr (m s n t) (h : ∀ u ⊆ s, a u = b u) : risk K a q m s n t = risk K b q m s n t := by
  induction m generalizing s t with
  | zero => rfl
  | succ m ih =>
    rw [risk,risk,h s Subset.rfl]
    exact sum_congr rfl fun i _ => ih _ _ (fun u hu => h u (hu.trans (erase_subset ..)))

theorem risk_average (m s n t) :
    ∑ v,q v*risk K a q m s n (insert v t) = risk K a q m s (n+1) t := by
  induction m generalizing s t with
  | zero => rfl
  | succ m ih =>
    simp only [risk,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← ih]
    exact sum_congr rfl fun v _ => by rw [insert_comm]

def cost (m : ℕ) : ℝ := 2^m * m.factorial
theorem cost_pos (m) : 0 < cost m := by unfold cost; positivity
theorem cost_step (m) : cost (m+1) = 2*(m+1 : ℕ)*cost m := by simp [cost,Nat.factorial_succ,pow_succ]; ring
theorem cost_mono : Monotone cost := monotone_nat_of_le_succ (by
  intro m; rw [cost_step]; push_cast; nlinarith [cost_pos m, Nat.cast_nonneg (α := ℝ) m])

/-- Only labels from the low faces are needed to produce the map on the skeleton.
Every face, regardless of size, also gets a label supported throughout its box intersection. -/
structure Boxes (k : ℕ) (I : Type*) where
  lo : I → V → ℝ
  hi : I → V → ℝ
  nonneg : ∀ i, 0 ≤ lo i
  mass : ∀ i, (1/2 : ℝ) ≤ ∑ v,lo i v
  small : ∀ i, energy K k (hi i) < 1 / cost k
variable {K} {k : ℕ} (D : Boxes K k I)
namespace Boxes
def In (s : Finset I) (p : V → ℝ) := ∀ i ∈ s, D.lo i ≤ p ∧ p ≤ D.hi i
def Live (s : Finset I) := ∃ p ∈ simplex V, D.In s p
theorem sub {s t} {p} (h : D.In s p) (ht : t ⊆ s) : D.In t p := fun i hi => h i (ht hi)
theorem live_sub {s t} (h : D.Live s) (ht : t ⊆ s) : D.Live t := by
  obtain ⟨p,hp,hs⟩ := h; exact ⟨p,hp,D.sub hs ht⟩
def Valid (a : Finset I → V) (s : Finset I) : Prop :=
  (∀ p, D.In s p → 0 < p (a s)) ∧
  (s.card ≤ k → ∀ q, 0 ≤ q → (∀ i ∈ s,q ≤ D.hi i) → risk K a q s.card s (k-s.card) ∅ < cost s.card / cost k)

theorem valid_congr {a b : Finset I → V} {s} (h : D.Valid a s) (he : ∀ u ⊆ s, b u = a u) : D.Valid b s := by
  refine ⟨fun p hp => by rw [he s Subset.rfl]; exact h.1 _ hp,fun hc q hq hb => ?_⟩
  rw [risk_congr K b a _ _ _ _ _ he]
  exact h.2 hc q hq hb

theorem select {m} {s : Finset I} (hs : s.card = m+1) (hl : D.Live s)
    (a : Finset I → V) (ha : ∀ u ⊆ s, u.card = m → u.Nonempty → D.Valid a u) :
    ∃ v, ∀ b : Finset I → V, b s = v → (∀ u ⊆ s, u.card ≤ m → b u = a u) → D.Valid b s := by
  have hn := card_pos.mp (by omega : 0 < s.card)
  obtain ⟨j,hj⟩ := (show s.Nonempty from hn)
  let l := D.lo j
  have pos {v} (hv : 0 < l v) (p) (h : D.In s p) : 0 < p v := hv.trans_le ((h j hj).1 v)
  have lm : 1/2 ≤ ∑ v,l v := D.mass j
  by_cases hk : m+1 ≤ k
  swap
  · have hv : ∃ v, 0 < l v := by
      by_contra! hh; have := sum_nonpos (s := univ) (fun v _ => hh v); linarith
    obtain ⟨v,hv⟩ := hv
    exact ⟨v,fun b he _ => ⟨fun p hp => he ▸ pos hv p hp,by omega⟩⟩
  let q := s.inf' hn D.hi
  have upper (i) (hi : i ∈ s) : q ≤ D.hi i := inf'_le D.hi hi
  have lq : l ≤ q := by
    obtain ⟨p,_,hp⟩ := hl
    exact le_inf' _ _ (fun i hi => (hp j hj).1.trans (hp i hi).2)
  have hq : 0 ≤ q := (D.nonneg j).trans lq
  let n := k-(m+1)
  have en : n+1 = k-m := by omega
  have er (i) (hi : i ∈ s) : (s.erase i).card = m := by rw [card_erase_of_mem hi,hs]; omega
  have hsmall (i) (hi : i ∈ s) : risk K a q m (s.erase i) (n+1) ∅ < cost m / cost k := by
    rw [en]
    by_cases hm : m = 0
    · subst m
      simpa [cost,risk, energy] using (failure_mono K hq (upper j hj) k ∅).trans_lt (D.small j)
    have hu := ha _ (erase_subset _ _) (er i hi) (card_pos.mp (by rw [er i hi]; omega))
    simpa [er i hi] using hu.2 (by rw [er i hi]; omega) q hq (fun u h => upper u (mem_of_mem_erase h))
  let f := fun v => ∑ i ∈ s,risk K a q m (s.erase i) n (insert v ∅)
  let c := cost (m+1) / cost k
  have cf : 0 ≤ c := (div_pos (cost_pos _) (cost_pos _)).le
  have hf (v) : 0 ≤ f v := sum_nonneg (fun _ _ => risk_nonneg K a _ hq ..)
  have hav : ∑ v,l v*f v < (1/2)*c := calc
    _ ≤ ∑ v,q v*f v := sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (lq v) (hf v))
    _ = ∑ i ∈ s,risk K a q m (s.erase i) (n+1) ∅ := by
      simp only [f,mul_sum]; rw [sum_comm]; simp only [risk_average]
    _ < ∑ _i ∈ s,cost m/cost k := sum_lt_sum_of_nonempty hn hsmall
    _ = _ := by simp only [sum_const,nsmul_eq_mul,hs,c,cost_step]; ring
  obtain ⟨v,hv,hf'⟩ : ∃ v, 0 < l v ∧ f v < c := by
    by_contra! hh
    have low : ∑ v,l v*c ≤ ∑ v,l v*f v := by
      apply sum_le_sum; intro v _
      rcases (show 0 ≤ l v from D.nonneg j v).eq_or_lt with e|e
      · rw [←e,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hh v e) e.le
    rw [←sum_mul] at low
    linarith [mul_le_mul_of_nonneg_right lm cf]
  refine ⟨v,fun b he heq => ⟨fun p hp => he ▸ pos hv p hp,fun _ r hr hb => ?_⟩⟩
  rw [hs]
  refine (risk_mono K b q hr (le_inf' _ _ hb) ..).trans_lt ?_
  rw [risk,he]
  refine lt_of_eq_of_lt ?_ hf'
  exact sum_congr rfl fun i hi => risk_congr K b a _ _ _ _ _ (fun u hu =>
    heq _ (hu.trans (erase_subset ..)) ((card_le_card hu).trans_eq (er i hi)))

theorem labels [Fintype I] [Nonempty V] : ∃ a : Finset I → V, ∀ s, s.Nonempty → D.Live s → D.Valid a s := by
  have h (m) : ∃ a : Finset I → V, ∀ s, s.card ≤ m → s.Nonempty → D.Live s → D.Valid a s := by
    induction m with
    | zero => exact ⟨fun _ => Classical.arbitrary V,fun s hs hn => by have := hn.card_pos; omega⟩
    | succ m ih =>
      obtain ⟨a,ha⟩ := ih
      have sel (s) (h : s.card = m+1 ∧ D.Live s) := D.select h.1 h.2 a
        (fun u hu hm hn => ha u hm.le hn (D.live_sub h.2 hu))
      let b := fun s => if h : s.card = m+1 ∧ D.Live s then (sel s h).choose else a s
      have he (s) (h : s.card ≤ m) : b s = a s := dite_eq_right (by omega)
      refine ⟨b,fun s hs hn hl => ?_⟩
      by_cases hm : s.card ≤ m
      · exact D.valid_congr (ha s hm hn hl) (fun u hu => he _ ((card_le_card hu).trans hm))
      have h : s.card = m+1 ∧ D.Live s := ⟨by omega,hl⟩
      exact (sel s h).choose_spec b (dite_eq_left h) (fun u _ => he u)
  obtain ⟨a,ha⟩ := h (Fintype.card I)
  exact ⟨a,fun s => ha s (card_le_univ _)⟩
end Boxes
end TopologicalFLM.Neighborhood
