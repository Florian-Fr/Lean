module

public import TopComb.GridVacancy.Labels

/-!
# Coordinates of the dual placement

The dual operation subtracts all masses from one and fixes the
correlations between distinct sites.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

variable [Fintype V] [Fintype α] (x : Layout K α)

omit [Fintype V] in
theorem moving_sum (f : α → ℝ)
    (hf : ∀ i, (x.val i).val.support.card ≠ 2 → f i = 0) :
    ∑ i : Moving x, f i.val = ∑ i, f i := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => (x.val i).val.support.card = 2) f
  rw [sum_eq_zero (f := fun i : {i // (x.val i).val.support.card ≠ 2} =>
    f i.val) (fun i _ => hf _ i.property),add_zero] at h
  exact h

theorem dual_mass (h : Thin K) (v : V) :
    (profile (dual x)).1 v = 1 - (profile x).1 v := by
  by_cases hv : ∀ i, (x.val i).val v = 0
  · let j : Labels x := .inr ⟨v,hv⟩
    have hj : ((dual x).val j).val v = 1 := by
      change (K.vertex v).val v = 1
      simp
    rw [mass (dual x) (i := j) (v := v) (by rw [hj]; exact one_ne_zero),hj]
    simp [profile,hv]
  push Not at hv
  obtain ⟨i,hi⟩ := hv
  rw [mass x hi]
  change (∑ k : Labels x, ((dual x).val k).val v) = _
  rw [Fintype.sum_sum_type]
  change (∑ k : Moving x, (reverse x k).val v) +
    (∑ j : Free x, (K.vertex j.val).val v) = _
  have hs (j : Free x) : (K.vertex j.val).val v = 0 := by
    by_contra hj
    exact hi ((stationary hj) ▸ j.property i)
  rw [sum_eq_zero (fun j _ => hs j),add_zero]
  simp only [reverse_apply]
  rw [moving_sum x (fun k => rest (x.val k) v) (fun _ e => vertex_rest h _ e v),
    Fintype.sum_eq_single i]
  · simp [rest,hi]
  intro j hj
  simp [rest,(x.property j i hj v).resolve_right hi]

theorem dual_pair (h : Thin K) (v w : V) :
    (profile (dual x)).2 v w = (profile x).2 v w := by
  by_cases he : v = w
  · simp [profile,pair,he]
  change (∑ k : Labels x, pair ((dual x).val k) v w) = _
  rw [Fintype.sum_sum_type]
  have hs (j : Free x) : pair (K.vertex j.val) v w = 0 := by
    rw [pair,ite_eq_right he]
    by_contra hn
    have hn := mul_ne_zero_iff.mp hn
    exact he ((stationary hn.1).symm.trans (stationary hn.2))
  change (∑ k : Moving x, pair (reverse x k) v w) +
    (∑ j : Free x, pair (K.vertex j.val) v w) = ∑ i, pair (x.val i) v w
  have hz (i : α) (hi : (x.val i).val.support.card ≠ 2) : pair (x.val i) v w = 0 := by
    rw [pair,ite_eq_right he,← rest_pair h _ he,vertex_rest h _ hi,zero_mul]
  rw [sum_eq_zero (fun j _ => hs j),add_zero,← moving_sum x _ hz]
  exact sum_congr rfl fun i _ => by
    rw [pair,pair,ite_eq_right he,ite_eq_right he,reverse_apply,reverse_apply,rest_pair h _ he]

theorem flipped (h : Thin K) : profile (dual x) = flip (profile x) :=
  Prod.ext (funext (dual_mass x h)) (funext fun v => funext (dual_pair x h v))

end TopComb.GridVacancy
