module

public import TopComb.Rips.Critical.CircleCrossings
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Comparison with an extremal cosine

If a bounded continuous function travels from its maximum to its minimum in
less than π/D, subtracting a suitable translate and multiple of cos(Dt)
produces more than D distinct roots on an open half-circle.
-/

noncomputable section
namespace TopComb.Rips

open Real Set

private lemma exists_comparison_amplitude {M c₀ c₁ : ℝ} (hm : 0<M) (hc₀ : c₀<1)
    (hc₁ : -1<c₁) : ∃ A>M, A*c₀ < M ∧ -M < A*c₁ := by
  let e := min (M-M*c₀) (M+M*c₁)/2
  have small₀ : 0 < M-M*c₀ := by nlinarith [mul_pos hm (sub_pos.mpr hc₀)]
  have small₁ : 0 < M+M*c₁ := by nlinarith [mul_pos hm (sub_pos.mpr hc₁)]
  have he : 0<e := half_pos (lt_min small₀ small₁)
  have he₀ : e < M-M*c₀ := by dsimp [e]; linarith [min_le_left (M-M*c₀) (M+M*c₁)]
  have he₁ : e < M+M*c₁ := by dsimp [e]; linarith [min_le_right (M-M*c₀) (M+M*c₁)]
  refine ⟨M+e,by linarith,?_,?_⟩
  · nlinarith [mul_pos he (sub_pos.mpr hc₀)]
  · nlinarith [mul_pos he (sub_pos.mpr hc₁)]

/-- A too-short peak-to-trough gap creates D+2 distinct intersections with one cosine. -/
theorem exists_many_cosine_crossings {D : ℕ} (hD : 0<D)
    (F : ℝ → ℝ) (cont : Continuous F) {M u v : ℝ} (hM : 0<M) (bound : ∀ t, |F t| ≤ M)
    (hu : F u=M) (hv : F v = -M) (ordered : u<v) (short : v-u<π/(D:ℝ)) :
    ∃ a A : ℝ, ∃ C : Finset ℝ, C.card = D+2 ∧
      (∀ t ∈ C, t ∈ Set.Ioo a (a+π) ∧ F t = A*cos ((D:ℝ)*(t-a))) ∧
      F a ≠ A*cos ((D:ℝ)*(a-a)) := by
  let w := π/(D:ℝ)
  let a := (u+v-w)/2
  have Dpos : (0:ℝ)<D := by exact_mod_cast hD
  have wpos : 0<w := div_pos pi_pos Dpos
  have turn : (D:ℝ)*w = π := by dsimp [w]; field_simp
  have a₀ : a<u := by dsimp [a,w]; linarith
  have a₁ : v<a+w := by change v < (u+v-w)/2+w; change v-u<w at short; linarith
  have phase {s : ℝ} (lo : a<s) (hi : s<a+w) : 0<(D:ℝ)*(s-a) ∧ (D:ℝ)*(s-a)<π :=
    ⟨mul_pos Dpos (sub_pos.mpr lo),turn ▸ mul_lt_mul_of_pos_left (by linarith) Dpos⟩
  obtain ⟨pu,pu'⟩ := phase a₀ (ordered.trans a₁)
  obtain ⟨pv,pv'⟩ := phase (a₀.trans ordered) a₁
  have hi : cos ((D:ℝ)*(u-a)) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (by exact le_rfl) pu'.le pu
  have lo : -1 < cos ((D:ℝ)*(v-a)) := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi pv.le le_rfl pv'
  obtain ⟨A,hA,comp₀,comp₁⟩ := exists_comparison_amplitude hM hi lo
  let f (s : ℝ) := F s - A*cos ((D:ℝ)*(s-a))
  have cf : Continuous f := cont.sub (by fun_prop)
  let t (i : Fin (D+1)) := a+(i.val:ℝ)*w
  have inc : StrictMono t := by
    intro i j hij
    have hval : (i.val : ℝ) < j.val := by exact_mod_cast (Fin.lt_def.mp hij)
    change a+_ < a+_
    linarith only [mul_lt_mul_of_pos_right hval wpos]
  have first : t 0 = a := by simp [t]
  have last : t (Fin.last D) = a+π := by simp [t,turn]
  have one : t ⟨1,by omega⟩ = a+w := by simp [t]
  have value (i : Fin (D+1)) : f (t i) = F (t i) - A*(-1:ℝ)^i.val := by
    have angle : (D:ℝ)*(t i-a) = (i.val:ℝ)*π := by dsimp [t]; rw [← turn]; ring
    dsimp only [f]
    rw [angle,cos_nat_mul_pi]
  have neg {i : Fin (D+1)} (p : Even i.val) : f (t i) < 0 := by
    rw [value,p.neg_one_pow]
    linarith [(abs_le.mp (bound (t i))).2]
  have pos {i : Fin (D+1)} (p : Odd i.val) : 0 < f (t i) := by
    rw [value,p.neg_one_pow]
    linarith [(abs_le.mp (bound (t i))).1]
  have cross (i : Fin D) : f (t i.castSucc) * f (t i.succ) < 0 := by
    rcases Nat.even_or_odd i.val with e | o
    · exact mul_neg_of_neg_of_pos (neg e) (pos (by simpa only [Fin.val_succ] using e.add_one))
    · exact mul_neg_of_pos_of_neg (pos o) (neg (by simpa only [Fin.val_succ] using o.add_one))
  have high : 0 < f u := by dsimp [f]; linarith
  have low : f v < 0 := by dsimp [f]; linarith
  have start : f (t 0) < 0 := neg (by change Even (0:ℕ); decide)
  have next : 0 < f (t ⟨1,by omega⟩) := pos (by change Odd (1:ℕ); decide)
  obtain ⟨C,number,roots⟩ := exists_extra_crossings t inc f cf cross hD (first ▸ a₀) ordered
    (one ▸ a₁) (mul_neg_of_neg_of_pos start high) (mul_neg_of_pos_of_neg high low)
    (mul_neg_of_neg_of_pos low next)
  refine ⟨a,A,C,number,?_,?_⟩
  · intro s hs
    obtain ⟨inside,zero⟩ := roots s hs
    exact ⟨by simpa only [first,last] using inside,sub_eq_zero.mp zero⟩
  · rw [first] at start
    exact (sub_neg.mp start).ne

end TopComb.Rips
