module

public import TopComb.Simplicial.Stars
public import TopologicalFLM.Simplex

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Neighborhood
open TopComb
open AbstractSimplicialComplex TauCeti.SetLike Topology
open scoped Classical
variable {I V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

def Good (s : Finset V) := s = ∅ ∨ s ∈ K
omit [Fintype V] in
theorem Good.sub {K : AbstractSimplicialComplex V} {t s : Finset V} (h : Good K s) (ht : t ⊆ s) : Good K t := by
  rcases t.eq_empty_or_nonempty with rfl|hne
  · exact .inl rfl
  rcases h with rfl|h
  · simp at ht; simp [ht] at hne
  exact .inr ((K.isRelLowerSet_faces h).2 ht hne)

/-- Each nonface contains a nonface of size at most k. -/
def Bounded (k : ℕ) := ∀ s, (∀ t ⊆ s, t.card ≤ k → Good K t) → Good K s

/-- Probability of a nonface after n independent samples in addition to t.
The recursion also evaluates the homogeneous polynomial on nonnegative weights. -/
def failure (p : V → ℝ) : ℕ → Finset V → ℝ
  | 0,t => if Good K t then 0 else 1
  | n+1,t => ∑ v,p v * failure p n (insert v t)
def energy (k : ℕ) (p : V → ℝ) := failure K p k ∅
variable {p q : V → ℝ}
theorem failure_cont (n : ℕ) (t) : Continuous (fun p => failure K p n t) := by
  induction n generalizing t with
  | zero => exact continuous_const
  | succ n ih => exact continuous_finsetSum _ (fun v _ => (continuous_apply v).mul (ih _))

theorem failure_nonneg (hp : 0 ≤ p) (n : ℕ) (t) : 0 ≤ failure K p n t := by
  induction n generalizing t with
  | zero => simp only [failure]; split_ifs <;> norm_num
  | succ n ih => exact sum_nonneg (fun v _ => mul_nonneg (hp v) (ih _))

theorem failure_mono (hp : 0 ≤ p) (hh : p ≤ q) (n : ℕ) (t) : failure K p n t ≤ failure K q n t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih => exact sum_le_sum fun v _ => mul_le_mul (hh v) (ih _) (failure_nonneg K hp _ _) ((hp v).trans (hh v))

theorem failure_one (hp : p ∈ simplex V) (n : ℕ) {t} (ht : ¬ Good K t) : failure K p n t = 1 := by
  induction n generalizing t with
  | zero => simp [failure,ht]
  | succ n ih =>
    have h (v : V) : failure K p n (insert v t) = 1 := ih (fun h => ht (h.sub (subset_insert ..)))
    simp [failure,h,hp.2]

def supp (p : V → ℝ) := (Finsupp.equivFunOnFinite.symm p).support
@[simp] theorem mem_supp {v : V} : v ∈ supp p ↔ p v ≠ 0 := Finsupp.mem_support_iff
theorem supp_nonempty (hp : p ∈ simplex V) : (supp p).Nonempty := by
  by_contra! hh
  have h (v) : p v = 0 := by simpa using (show v ∉ supp p by simp [hh])
  simpa [h] using hp.2

theorem failure_zero (hs : Good K (supp p)) (n : ℕ) {t} (ht : t ⊆ supp p) : failure K p n t = 0 := by
  induction n generalizing t with
  | zero => simp [failure,hs.sub ht]
  | succ n ih =>
    apply sum_eq_zero
    intro v _
    by_cases hz : p v = 0
    · simp [hz]
    rw [ih (insert_subset (mem_supp.mpr hz) ht),mul_zero]

theorem good_of_zero (hp : p ∈ simplex V) (s : Finset V) (hs : s ⊆ supp p) {n} (hn : s.card ≤ n)
    {t} (h : failure K p n t = 0) : Good K (s ∪ t) := by
  induction s using Finset.induction generalizing t n with
  | empty =>
    rw [empty_union]
    by_contra hh
    rw [failure_one K hp n hh] at h
    exact one_ne_zero h
  | @insert v s hv ih =>
    rw [card_insert_of_notMem hv] at hn
    cases n with
    | zero => omega
    | succ n =>
      have e := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp.1 i) (failure_nonneg K hp.1 n (insert i t)))).mp h v (mem_univ _)
      have := ih (subset_trans (subset_insert ..) hs) (by omega : s.card ≤ n)
        ((mul_eq_zero.mp e).resolve_left (mem_supp.mp (hs (mem_insert_self ..))))
      simpa using this

theorem zero_locus (hp : p ∈ simplex V) {k} (h : Bounded K k) : energy K k p = 0 ↔ supp p ∈ K := by
  constructor
  · intro e
    have hh := h (supp p) (fun t ht hk => by simpa using good_of_zero K hp t ht hk e)
    exact hh.resolve_left (supp_nonempty hp).ne_empty
  intro hs
  exact failure_zero K (.inr hs) k (empty_subset _)

def coord : C(K.Realization,V → ℝ) := ⟨fun x => x.val,K.continuous_realization_coe⟩
@[simp] theorem supp_coord (x : K.Realization) : supp (coord K x) = x.val.support := by unfold supp coord; simp
theorem coord_prob (x : K.Realization) : coord K x ∈ simplex V := by
  have hx := K.mem_convexHull_carrier x
  rw [carrier_val,Finset.coe_image,mem_standardSimplex_iff] at hx
  refine ⟨hx.1,?_⟩
  simpa [coord,Finsupp.sum_fintype] using hx.2.1

theorem energy_coord (k) (x : K.Realization) : energy K k (coord K x) = 0 :=
  failure_zero K (.inr (by rw [supp_coord]; exact K.support_mem x)) _ (empty_subset _)

def realize (p : V → ℝ) (hp : p ∈ simplex V) (hs : Good K (supp p)) : K.Realization := by
  let x := Finsupp.equivFunOnFinite.symm p
  refine ⟨x,mem_realization_iff.mpr ⟨x.support,hs.resolve_left (supp_nonempty hp).ne_empty,?_⟩⟩
  rw [Finset.coe_image,mem_standardSimplex_iff]
  refine ⟨hp.1,?_,Subset.rfl⟩
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hp.2

def lift {X : Type*} [TopologicalSpace X] (u : C(X,V → ℝ)) (hp : ∀ x, u x ∈ simplex V)
    (hs : ∀ x, Good K (supp (u x))) : C(X,K.Realization) :=
  ⟨fun x => realize K (u x) (hp x) (hs x),
    (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.isInducing.continuous_iff.mpr u.continuous⟩

theorem zero_set {k} (h : Bounded K k) : {p ∈ simplex V | energy K k p = 0} = Set.range (coord K) := by
  ext p
  exact ⟨fun ⟨hp,hz⟩ => ⟨realize K p hp (.inr ((zero_locus K hp h).mp hz)),rfl⟩,
    fun ⟨x,hx⟩ => hx ▸ ⟨coord_prob K x,energy_coord K k x⟩⟩
end TopologicalFLM.Neighborhood
