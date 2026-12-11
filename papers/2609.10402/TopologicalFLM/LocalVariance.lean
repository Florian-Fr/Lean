module

public import TopologicalFLM.SampleDimension

@[expose] public section
noncomputable section
namespace TopologicalFLM.Sampling
open TopComb

open TauCeti Topology Finset Module
open scoped Classical
variable {V J : Type*} [Fintype V]

/-- Maximum variance of a [0,1]-valued kernel with mean at most ε. -/
def varianceBudget (ε : ℝ) := if ε ≤ 1/2 then ε*(1-ε) else 1/4
theorem budget_pos {ε : ℝ} (h : 0 < ε) : 0 < varianceBudget ε := by
  unfold varianceBudget;split_ifs <;> nlinarith
theorem budget_le {ε : ℝ} : varianceBudget ε ≤ ε ∧ varianceBudget ε ≤ 1/4 := by
  unfold varianceBudget;split_ifs <;> constructor <;> nlinarith [sq_nonneg (ε-1/2),sq_nonneg ε]
theorem variance_le {a ε : ℝ} (h : a ≤ ε) : a*(1-a) ≤ varianceBudget ε := by
  unfold varianceBudget;split_ifs with e
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-a-ε by linarith)]
  nlinarith [sq_nonneg (a-1/2)]

theorem centered_bound {p : V → ℝ} (hp : p ∈ simplex V) {b : Kernel V} (hb : Unit b)
    (n : ℕ) (S : List V → ℝ) (hS : avg p n S = 0) {ε} (he : 0 < ε) (hμ : avg p n b ≤ ε) :
    (avg p n (fun l => S l*b l))^2 ≤ varianceBudget ε*avg p n (fun l => (S l)^2) := by
  let t := avg p n (fun l => S l*b l)
  let μ := avg p n b
  let v := varianceBudget ε
  have h := avg_nonneg hp.1 n (b := fun l => v^2*(S l)^2 +
    (-2*v*t)*(S l*b l) + (2*v*t*μ)*S l + (t^2*(1-2*μ))*b l + t^2*μ^2) (by
      intro l
      have e := mul_nonneg (mul_nonneg (sq_nonneg t) (hb l).1) (sub_nonneg.mpr (hb l).2)
      nlinarith only [sq_nonneg (v*S l-t*(b l-μ)),e])
  simp only [avg_add,avg_mul,hS,avg_const hp,mul_zero,add_zero] at h
  have hm := mul_le_mul_of_nonneg_left (variance_le hμ) (sq_nonneg t)
  apply le_of_mul_le_mul_left _ (budget_pos he)
  dsimp only [v,t,μ] at h hm
  nlinarith only [h,hm]

theorem local_dimension [Nonempty V] (k : ℕ) (hk : 1 ≤ k) (b : Kernel V) (hb : Unit b)
    (a η : ℝ) (ha : 0 < a) (hη : 0 ≤ η) (R : Z V → ℝ) (x : Z V)
    (hr : ContDiffAt ℝ 2 R x) (hr' : ∀ v, 0 ≤ hessianQuadraticForm R x v)
    (hp : ∀ v, 0 < decode x v) {ε : ℝ} (he : 0 < ε) (hm : avg (decode x) k b ≤ ε) (W : Submodule ℝ (Z V))
    (hW : ∀ w : W,hessianQuadraticForm (fun y => potential k b a η (decode y)+R y) x w.val ≤ 0) :
    a^2*(finrank ℝ W : ℝ) ≤ 2*k*((k : ℝ)-1)*varianceBudget ε := by
  let p := decode x
  let z : W →ₗ[ℝ] (V → ℝ) := (zeroSum V).subtype.comp W.subtype
  let m := finrank ℝ W
  have hz : Function.Injective z := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hs : ∀ w, ∑ i,z w i = 0 := fun w => w.val.property
  obtain ⟨f,hf⟩ := @directions V _ W _ _ z hz hs p hp
    ⟨fun i => (hp i).le,decode_sum x⟩
  let u := fun j i => z (f j) i / p i
  change System p u at hf
  have h (j : Fin m) : avg p k (fun l => pair (u j) l*b l) ≤ -a := by
    have e := hW (f j)
    rw [hessian k b a η R x _ hr hp] at e
    change avg p k (fun l => pair (u j) l*b l) + a*(∑ v,p v*(u j v*u j v)) +
      η*(∑ v,(u j v)^2) + hessianQuadraticForm R x (f j).val ≤ 0 at e
    rw [hf.orth j j,ite_eq_left rfl] at e
    linarith [hr' (f j).val,show 0 ≤ η*(∑ v,(u j v)^2) by positivity]
  let t := avg p k (fun l => traceScore u l*b l)
  have hh : a*m ≤ -t := by
    have e := sum_le_sum (s := univ) (fun j _ => h j)
    have eq : t = ∑ j,avg p k (fun l => pair (u j) l*b l) := by simp only [t,traceScore,sum_mul,avg_sum]
    rw [←eq] at e; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e; linarith
  have hu : t^2 ≤ 2*k*((k : ℝ)-1)*varianceBudget ε*m := by
    have hh := centered_bound hf.prob hb k _ (trace_mean hf k) he hm
    rw [trace_second hf,Fintype.card_fin] at hh
    nlinarith only [hh]
  change a^2*(m : ℝ) ≤ _
  by_cases hm : m = 0
  · rw [hm,Nat.cast_zero,mul_zero]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := budget_pos he;positivity
  have hpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [pow_le_pow_left₀ (mul_nonneg ha.le hpos.le) hh 2,hu]

theorem local_index [Nonempty V] (k : ℕ) (hk : 1 ≤ k) (b : Kernel V) (hb : Unit b)
    (a η : ℝ) (ha : 0 < a) (hη : 0 ≤ η) (R : Z V → ℝ) (x : Z V)
    (hr : ContDiffAt ℝ 2 R x) (hr' : ∀ v, 0 ≤ hessianQuadraticForm R x v)
    (hp : ∀ v, 0 < decode x v) {ε : ℝ} (he : 0 < ε) (hm : avg (decode x) k b ≤ ε) :
    a^2*(morseIndex (fun y => potential k b a η (decode y)+R y) x : ℝ) ≤ 2*k*((k : ℝ)-1)*varianceBudget ε := by
  let G := fun y => potential k b a η (decode y)+R y
  obtain ⟨W,hd,hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (hessianQuadraticForm G x)
  rw [morseIndex_def,←hd]
  apply local_dimension k hk b hb a η ha hη R x hr hr' hp he hm W
  intro v
  by_cases hv : v = 0
  · simp [hv]
  exact neg_nonneg.mp (hneg v hv).le
end TopologicalFLM.Sampling
