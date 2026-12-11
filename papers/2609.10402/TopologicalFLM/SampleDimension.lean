module

public import TopologicalFLM.SampleVariance
public import TopologicalFLM.Affine

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Sampling
open TopComb
open TauCeti Topology
open scoped Classical
variable {V J : Type*} [Fintype V]

open Module
open scoped RealInnerProductSpace
theorem directions {W : Type*} [AddCommGroup W] [Module ℝ W] (z : W →ₗ[ℝ] (V → ℝ))
    (hz : Function.Injective z) (hs : ∀ w, ∑ i,z w i = 0) (p : V → ℝ)
    (hp : ∀ i, 0 < p i) (hu : p ∈ simplex V) :
    ∃ f : Fin (finrank ℝ W) → W, System p (fun j i => z (f j) i / p i) := by
  have hp' (j : V) : √(p j) ≠ 0 := (Real.sqrt_pos.mpr (hp j)).ne'
  let f : W →ₗ[ℝ] EuclideanSpace ℝ V :=
    { toFun := fun x => WithLp.toLp 2 (fun j => z x j / √(p j))
      map_add' := by
        intro x y
        ext j
        change z (x + y) j / _ = z x j / _ + z y j / _
        rw [map_add, Pi.add_apply, add_div]
      map_smul' := by
        intro c x
        ext j
        change z (c • x) j / _ = c * (z x j / _)
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc] }
  have hf : Function.Injective f := by
    intro x y h
    apply hz
    funext j
    exact (div_left_inj₀ (hp' j)).mp (congrArg (fun w : EuclideanSpace ℝ V => w j) h)
  have hd : finrank ℝ f.range = finrank ℝ W := LinearMap.finrank_range_of_inj hf
  rw [←hd]
  let b := stdOrthonormalBasis ℝ f.range
  let e : Fin (finrank ℝ f.range) → EuclideanSpace ℝ V := fun j => b j
  have he : Orthonormal ℝ e := b.orthonormal.comp_linearIsometry f.range.subtypeₗᵢ
  have hav (j) : ∃ w, f w = e j := (b j).property
  choose u hu' using hav
  refine ⟨u,hu,fun j => ?_,fun i j => ?_⟩
  · convert hs (u j) using 1; exact sum_congr rfl fun v _ => by field_simp [(hp v).ne']
  have h := orthonormal_iff_ite.mp he i j
  rw [←hu',←hu',PiLp.inner_apply] at h
  classical
  trans (∑ v,⟪(f (u i)) v,(f (u j)) v⟫)
  · apply sum_congr rfl
    intro v _
    rw [Real.inner_apply]
    change p v * (z (u i) v / p v * (z (u j) v / p v)) = z (u i) v / √(p v) * (z (u j) v / √(p v))
    field_simp [(hp v).ne',hp' v]
    rw [Real.sq_sqrt (hp v).le]
    ring
  by_cases hh : i=j <;> simpa [hh] using h

def potential (k : ℕ) (b : Kernel V) (a η : ℝ) (p : V → ℝ) :=
  avg p k b + a * (∑ v,p v * Real.log (p v)) + (-η) * ∑ v,Real.log (p v)

theorem hessian (k) (b : Kernel V) (a η : ℝ) (R : Z V → ℝ) (x w : Z V) (hr : ContDiffAt ℝ 2 R x)
    (hp : ∀ v, 0 < decode x v) :
    let p := decode x
    let u := fun i => w.val i / p i
    hessianQuadraticForm (fun y => potential k b a η (decode y) + R y) x w =
      avg p k (fun l => pair u l*b l) + a*(∑ v,p v*(u v*u v)) + η*(∑ v,(u v)^2) + hessianQuadraticForm R x w := by
  let p := decode x
  let u := fun i => w.val i / p i
  have hn (i) := (hp i).ne'
  have h (i) : Jet x w (fun y => decode y i) (w.val i) 0 :=
    Jet.affine (uniform V i) ((ContinuousLinearMap.proj i).comp (zeroSum V).subtypeL)
  have e (i) : w.val i^2 / decode x i = p i*(u i*u i) := by unfold u p; field_simp [hn i]
  have h₁ := jet (g := decode) u (fun i => show Jet x w _ _ _ by
    rw [show decode x i * u i = w.val i by unfold u p;field_simp [hn i]]; exact h i) k b
  have h₂ := (Jet.sum (fun j => (h j).mul_log (hn j)) univ).scale a
  have h₃ := (Jet.sum (fun j => (h j).log (hn j)) univ).scale (-η)
  have h₄ : Jet x w R _ _ := ⟨hr,rfl,rfl⟩
  simpa only [hessianQuadraticForm_apply,potential,zero_div,zero_sub,sum_neg_distrib,neg_mul_neg,e] using
    (((h₁.add h₂).add h₃).add h₄).second

theorem dimension [Nonempty V] (k : ℕ) (hk : 1 ≤ k) (b : Kernel V) (hb : Unit b)
    (a η : ℝ) (ha : 0 < a) (hη : 0 ≤ η) (R : Z V → ℝ) (x : Z V)
    (hr : ContDiffAt ℝ 2 R x) (hr' : ∀ v, 0 ≤ hessianQuadraticForm R x v)
    (hp : ∀ v, 0 < decode x v) (W : Submodule ℝ (Z V))
    (hW : ∀ w : W,hessianQuadraticForm (fun y => potential k b a η (decode y)+R y) x w.val ≤ 0) :
    a^2*(finrank ℝ W : ℝ) ≤ k*((k : ℝ)-1)/2 := by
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
  have hu : t^2 ≤ k*((k : ℝ)-1)/2*m := by simpa using trace_bound hf hb k
  change a^2*(m : ℝ) ≤ _
  by_cases hm : m = 0
  · rw [hm,Nat.cast_zero,mul_zero]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  have hpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [pow_le_pow_left₀ (mul_nonneg ha.le hpos.le) hh 2,hu]

theorem index_bound [Nonempty V] (k : ℕ) (hk : 1 ≤ k) (b : Kernel V) (hb : Unit b)
    (a η : ℝ) (ha : 0 < a) (hη : 0 ≤ η) (R : Z V → ℝ) (x : Z V)
    (hr : ContDiffAt ℝ 2 R x) (hr' : ∀ v, 0 ≤ hessianQuadraticForm R x v)
    (hp : ∀ v, 0 < decode x v) :
    a^2*(morseIndex (fun y => potential k b a η (decode y)+R y) x : ℝ) ≤ k*((k : ℝ)-1)/2 := by
  let G := fun y => potential k b a η (decode y)+R y
  obtain ⟨W,hd,hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (hessianQuadraticForm G x)
  rw [morseIndex_def,←hd]
  apply dimension k hk b hb a η ha hη R x hr hr' hp W
  intro v
  by_cases hv : v = 0
  · simp [hv]
  exact neg_nonneg.mp (hneg v hv).le
end TopologicalFLM.Sampling
