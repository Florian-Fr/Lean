module

public import Trapezoid.RegularDimension
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! # Weighted evaluations and the Boltyansky–Ryzhkov–Shashkin bound -/

noncomputable section
namespace Trapezoid
open Finset Function Metric Module Set

/-- Equation (2): add the images of the labeled points with their indicated weights. -/
def weightedEvaluation {d n k : ℕ} (f : E d → E n)
    (p : (Fin k → E d) × (Fin k → ℝ)) : E n := ∑ i, p.2 i • f (p.1 i)

/-- Restrict the i-th point to its own set, and allow any nonzero real weight. -/
def evaluationDomain {d k : ℕ} (D : Fin k → Set (E d)) : Set ((Fin k → E d) × (Fin k → ℝ)) :=
  {p | ∀ i, p.1 i ∈ D i ∧ p.2 i ≠ 0}

@[fun_prop] theorem continuous_weightedEvaluation {d n k : ℕ} {f : E d → E n} (hf : Continuous f) :
    Continuous (weightedEvaluation (k := k) f) := by
  unfold weightedEvaluation
  fun_prop

/-- Regularity on r-tuples implies independence on any finite support of size at most r,
by completing it to an r-tuple. -/
theorem IsKRegular.independent_on_finset {d n r : ℕ} [Infinite (E d)] {f : E d → E n}
    (h : IsKRegular r f) (T : Finset (E d)) (hc : T.card ≤ r) :
    LinearIndependent ℝ (fun x : T => f x.val) := by
  classical
  obtain ⟨S,hsub,hsize⟩ := Infinite.exists_superset_card_eq T r hc
  let e : S ≃ Fin r := S.equivFin.trans (finCongr hsize)
  let x : Fin r → E d := fun j => (e.symm j).val
  have basis := h.2 x (Subtype.val_injective.comp e.symm.injective)
  let inclusion (t : T) : S := ⟨t.val,hsub t.property⟩
  have hin : Injective inclusion := fun _ _ eq => Subtype.ext (congrArg (fun a : S => a.val) eq)
  simpa [x,Function.comp_def,inclusion] using basis.comp (e ∘ inclusion) (e.injective.comp hin)

private theorem atomic_coefficient {k : ℕ} {A : Type*} [DecidableEq A] (x : Fin k → A)
    (w : Fin k → ℝ) (p : A) (i : Fin k) (off : ∀ j, j≠i → x j ≠ p) :
    (∑ j, Finsupp.single (x j) (w j)) p = if x i = p then w i else 0 := by
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single i]
  · simp [Finsupp.single_apply]
  · intro j _ h
    simp [off j h]
  · simp

/-- On products of pairwise disjoint sets with nonzero weights, Equation (2)
is injective. Linear independence distinguishes the coefficient at each point
in the union of the two supports. -/
theorem weightedEvaluation_injOn {d n k : ℕ} [Infinite (E d)] {f : E d → E n}
    (h : IsKRegular (2*k) f) (D : Fin k → Set (E d)) (hd : Pairwise (Disjoint on D)) :
    InjOn (weightedEvaluation f) (evaluationDomain D) := by
  classical
  rintro ⟨x,w⟩ hx ⟨y,v⟩ hy eq
  change ∀ i, x i ∈ D i ∧ w i ≠ 0 at hx
  change ∀ i, y i ∈ D i ∧ v i ≠ 0 at hy
  let T := (Finset.univ.image x) ∪ (Finset.univ.image y)
  have hc : T.card ≤ 2*k := calc
    _ ≤ (Finset.univ.image x).card + (Finset.univ.image y).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin k)).card + (Finset.univ : Finset (Fin k)).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [two_mul]
  let X (i : Fin k) : T := ⟨x i,mem_union_left _ (mem_image_of_mem x (mem_univ i))⟩
  let Y (i : Fin k) : T := ⟨y i,mem_union_right _ (mem_image_of_mem y (mem_univ i))⟩
  have same : (∑ j, Finsupp.single (X j) (w j)) = ∑ j, Finsupp.single (Y j) (v j) := by
    apply (h.independent_on_finset T hc).finsuppLinearCombination_injective
    simpa only [map_sum,Finsupp.linearCombination_single,X,Y,weightedEvaluation] using eq
  have coeff (i : Fin k) : w i = if Y i = X i then v i else 0 := by
    have offX (j : Fin k) (hj : j≠i) : X j ≠ X i := by
      intro he
      have hv : x j = x i := congrArg (fun a : T => a.val) he
      exact Set.disjoint_left.mp (hd hj) (hx j).1 (hv ▸ (hx i).1)
    have offY (j : Fin k) (hj : j≠i) : Y j ≠ X i := by
      intro he
      have hv : y j = x i := congrArg (fun a : T => a.val) he
      exact Set.disjoint_left.mp (hd hj) (hy j).1 (hv ▸ (hx i).1)
    have c := congrArg (fun l : T →₀ ℝ => l (X i)) same
    simpa only [atomic_coefficient X w (X i) i offX,atomic_coefficient Y v (X i) i offY,ite_true] using c
  have equal (i : Fin k) : Y i = X i := by
    by_contra hn
    exact (hx i).2 (by simpa [hn] using coeff i)
  exact Prod.ext (funext fun i => congrArg Subtype.val (equal i).symm)
    (funext fun i => by simpa [equal i] using coeff i)

private theorem isOpen_evaluationDomain {d k : ℕ} {D : Fin k → Set (E d)} (hD : ∀ i, IsOpen (D i)) :
    IsOpen (evaluationDomain D) := by
  unfold evaluationDomain
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact ((hD i).preimage ((continuous_apply i).comp continuous_fst)).inter
    (isOpen_ne.preimage ((continuous_apply i).comp continuous_snd))

/-- A continuous injection on a nonempty open set cannot decrease Euclidean dimension.
An alleged decrease, followed by inclusion into a proper subspace, contradicts invariance of domain. -/
private theorem finrank_le_of_injOn_open {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {U : Set X}
    (ho : IsOpen U) (hne : U.Nonempty) {f : X → Y} (hf : ContinuousOn f U) (hi : InjOn f U) :
    finrank ℝ X ≤ finrank ℝ Y := by
  by_contra! h
  obtain ⟨ι,hι⟩ := finrank_le_iff_exists_linearMap.mp h.le
  have op : IsOpen ((ι ∘ f) '' U) := ho.image_of_continuousOn_of_injOn
    (ι.continuous_of_finiteDimensional.comp_continuousOn hf) (hι.comp_injOn hi) (E := X) (F := X) rfl
  have sub : (ι ∘ f) '' U ⊆ LinearMap.range ι := fun _ ⟨x,_,hx⟩ => ⟨f x,hx⟩
  have top : LinearMap.range ι = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' _ ((hne.image _).mono (interior_maximal sub op))
  have rank := LinearMap.finrank_range_of_inj hι
  rw [top,finrank_top] at rank
  exact h.ne rank.symm

/-- The elementary bound in §3: a 2k-regular map from d-space requires
a target of dimension at least (d+1)k. -/
theorem IsKRegular.even_dim_bound {d n k : ℕ} {f : E d → E n} (h : IsKRegular (2*k) f) (hd : 1 ≤ d) :
    (d+1)*k ≤ n := by
  let j : Fin d := ⟨0,hd⟩
  let : Infinite (E d) := infinite_space hd
  let c (i : Fin k) : E d := EuclideanSpace.single j (i.val : ℝ)
  let D (i : Fin k) := ball (c i) (1/2 : ℝ)
  have disj : Pairwise (Disjoint on D) := by
    intro i l hil
    apply ball_disjoint_ball
    rw [show dist (c i) (c l) = |(i.val : ℝ) - l.val| by
      simpa only [c,Real.dist_eq] using PiLp.dist_single_same 2 (fun _ : Fin d => ℝ) j (i.val : ℝ) (l.val : ℝ)]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hil) with hlt | hgt
    · have gap : (i.val:ℝ)+1 ≤ l.val := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have gap : (l.val:ℝ)+1 ≤ i.val := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  have openDomain := isOpen_evaluationDomain (D := D) (fun _ => isOpen_ball)
  have hasPoint : (evaluationDomain D).Nonempty :=
    ⟨(c,fun _ => 1),fun _ => ⟨mem_ball_self (by norm_num),one_ne_zero⟩⟩
  have bound := finrank_le_of_injOn_open openDomain hasPoint
    (continuous_weightedEvaluation h.1).continuousOn (weightedEvaluation_injOn h D disj)
  rw [Nat.add_mul,one_mul]
  simpa [Module.finrank_prod,Module.finrank_pi_fintype,Nat.mul_comm] using bound

/-- The estimate of Boltyansky, Ryzhkov and Shashkin for `ℝᵈ` and the even order `2k`, in terms of
the least dimension. -/
theorem boltyansky_ryzhkov_shashkin {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (d+1)*k ≤ regularDimension d (2*k) := by
  obtain ⟨f,hf⟩ := exists_at_regularDimension d (2*k)
  exact hf.even_dim_bound hd

end Trapezoid
