module

public import TopComb.Convex.NetworkAF
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extending the network inequality to the boundary

A fixed linear adjustment makes the degree a continuous function of
the support vectors. Adding a small positive multiple of the original
support makes each compatible vector ample on the face and all its
subfaces. The inequality passes to the limit as the multiple tends
to zero.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical

namespace TopComb.Network

variable {V E : Type*} [Fintype V] [Fintype E] {G : Network V E}
    {h : E → ℝ} {F : Finset E} (hb : G.Bounded) (hs : G.Simple h) (hf : G.Valid h F)

omit [Fintype V] [Fintype E] in
private theorem continuous_adjust (hs : G.Simple h) (hf : G.Valid h F) :
    ∃ T : (E → ℝ) → (V → ℝ), Continuous T ∧
      ∀ x, ∀ i ∈ F, x i + G.grad (T x) i = 0 := by
  have h₀ (i : E) := hs F hf (fun j => if j = i then 1 else 0)
  choose p hp using h₀
  let T (x : E → ℝ) (v : V) := ∑ i ∈ F, x i * p i v
  refine ⟨T, ?_, ?_⟩
  · unfold T
    fun_prop
  intro x j hj
  simp only [T, grad, ← sum_sub_distrib, ← mul_sub]
  rw [sum_eq_single_of_mem j hj]
  · have he : G.grad (p j) j = -1 := by
      have ht := hp j j hj
      simp at ht
      linarith
    change x j + x j * G.grad (p j) j = 0
    rw [he]
    ring
  · intro i _ hij
    have he : G.grad (p i) j = 0 := by simpa [Ne.symm hij] using hp i j hj
    exact mul_eq_zero_of_right _ he

include hb hs hf in
/-- Continuity for any finite list of continuously varying support vectors. -/
theorem degree_continuous {A : Type*} [TopologicalSpace A] (L : List (A → E → ℝ))
    (hc : F.card + L.length + 1 = Fintype.card V) (ha : ∀ f ∈ L, Continuous f) :
    Continuous fun t => G.degree h F (L.map fun f => f t) := by
  induction L generalizing F with
  | nil => exact continuous_const
  | cons x L ih =>
    obtain ⟨T,hT,hp⟩ := continuous_adjust hs hf
    have hx : Continuous x := ha x (by simp)
    have hL (f) (h : f ∈ L) := ha f (List.mem_cons_of_mem _ h)
    have he (t : A) : G.degree h F ((x :: L).map fun f => f t) =
        ∑ i ∈ G.link h F, (x t i + G.grad (T (x t)) i) *
          G.degree h (insert i F) (L.map fun f => f t) := by
      exact degree_at (L := L.map fun f => f t) hb hs hf
        (by rw [List.length_map]; rw [List.length_cons] at hc; omega) (hp (x t))
    simp_rw [he]
    refine continuous_finsetSum _ fun i hi => Continuous.mul ?_ ?_
    · unfold grad
      fun_prop
    · obtain ⟨hin,hiv⟩ := G.mem_link.mp hi
      refine ih hiv ?_ hL
      rw [card_insert_of_notMem hin]
      rw [List.length_cons] at hc
      omega

omit [Fintype V] in
private theorem perturb (hs : G.Simple h) {a : E → ℝ} (hf : G.Valid h F)
    (ha : G.Valid a F) {t : ℝ} (ht : 0 < t) : G.Strict (a + t • h) F := by
  obtain ⟨p,hp,hpe⟩ := ha
  obtain ⟨r,hr,hre⟩ := simple_strict hs hf
  have he (i : E) : (a + t • h) i + G.grad (p + t • r) i =
      (a i + G.grad p i) + t * (h i + G.grad r i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, grad]
    ring
  refine ⟨p + t • r, fun i hi => ?_, fun i hi => ?_⟩
  · rw [he]
    exact add_pos_of_nonneg_of_pos (hp i) (mul_pos ht (hr i hi))
  · rw [he, hpe i hi, hre i hi, mul_zero, add_zero]


include hb hs hf in
/-- Alexandrov–Fenchel on a face for support vectors compatible with
that face and all its subfaces. Compatibility outside the face is unnecessary. -/
theorem degree_af_limit (L : List (E → ℝ)) (hc : F.card + L.length + 3 = Fintype.card V)
    (ha : ∀ a ∈ L, ∀ D, F ⊆ D → G.Valid h D → G.Valid a D)
    (x y : E → ℝ) (hy : 0 < G.degree h F (y :: y :: L)) :
    G.degree h F (x :: x :: L) * G.degree h F (y :: y :: L) ≤
      G.degree h F (x :: y :: L)^2 := by
  let P (t : ℝ) := L.map (fun a => a + t • h)
  have ht (u v : E → ℝ) : Tendsto (fun t => G.degree h F (u :: v :: P t))
      (𝓝[>] (0 : ℝ)) (𝓝 (G.degree h F (u :: v :: L))) := by
    let S : List (ℝ → E → ℝ) :=
      (fun _ => u) :: (fun _ => v) :: L.map (fun a t => a + t • h)
    have hS : Continuous fun t => G.degree h F (S.map fun f => f t) := by
      refine degree_continuous hb hs hf S ?_ ?_
      · simp only [S, List.length_cons, List.length_map]
        omega
      intro f hf
      simp only [S, List.mem_cons, List.mem_map] at hf
      rcases hf with rfl|rfl|⟨a,_,rfl⟩ <;> fun_prop
    have hfun : Continuous fun t => G.degree h F (u :: v :: P t) := by
      simpa only [S, List.map_cons, List.map_map, Function.comp_def, P] using hS
    have hz : P 0 = L := by simp [P]
    rw [← hz]
    exact hfun.continuousAt.continuousWithinAt
  apply le_of_tendsto_of_tendsto ((ht x x).mul (ht y y)) ((ht x y).pow 2)
  filter_upwards [self_mem_nhdsWithin, (ht y y).eventually (lt_mem_nhds hy)] with t ht₀ ht'
  refine degree_af hb hs hf (P t) ?_ ?_ x y ht'
  · simpa only [P, List.length_map] using hc
  intro b hb' D hd hv
  obtain ⟨a,h₁,rfl⟩ := List.mem_map.mp hb'
  exact perturb hs hv (ha a h₁ D hd hv) ht₀

end TopComb.Network
