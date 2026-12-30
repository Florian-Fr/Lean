module

public import TopComb.Convex.NetworkPlane
public import TopComb.Convex.NetworkFacesLink
public import TopComb.Convex.NetworkMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Alexandrov–Fenchel inequality for network degrees

The restriction of a mixed degree to two variable entries is a quadratic
form on the facets. In dimension two, the gradients in its kernel give
the inequality directly. In higher dimensions, fix one ample entry and
translate it to be positive on the facets. Expanding along this entry
and applying the induction hypothesis separately on each facet gives
the local bound for the hyperbolicity criterion.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TopComb.Network

variable {V E : Type*} [Fintype V] [Fintype E] {G : Network V E}
    {h : E → ℝ} {F : Finset E} {L : List (E → ℝ)}

namespace AF

omit [Fintype E] in
private theorem reverse_cauchy {s : Finset E} {M : E → E → ℝ} {a : E → ℝ}
    (hsym : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    (hh : ∀ u, q s M u a = 0 → q s M u u ≤ 0)
    (x y : E → ℝ) (hy : 0 < q s M y y) :
    q s M x x * q s M y y ≤ q s M x y ^ 2 := by
  have hya : q s M y a ≠ 0 := fun h => hy.not_ge (hh y h)
  have hzero : q s M (q s M y a • x + (-(q s M x a)) • y) a = 0 := by
    rw [q_add_left, q_smul_left, q_smul_left]
    ring
  have hz := hh _ hzero
  rw [q_add_left, q_add_right, q_add_right] at hz
  simp only [q_smul_left, q_smul_right, q_comm hsym y x] at hz
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hya)
  linarith only [mul_nonpos_of_nonpos_of_nonneg hz hy.le,
    sq_nonneg (q s M y a * q s M x y - q s M x a * q s M y y)]

omit [Fintype V] in
private theorem mv_cut (G : Network V E) (h : E → ℝ) (F : Finset E) (M : E → E → ℝ)
    (x : E → ℝ) (i : E) :
    mv (G.link h F) M x i =
      mv (G.link h F) M (fun j => if j ∈ F then 0 else x j) i := by
  refine sum_congr rfl fun j hj => ?_
  simp [ (G.mem_link.mp hj).1]

omit [Fintype V] in
private theorem q_cut (G : Network V E) (h : E → ℝ) (F : Finset E) (M : E → E → ℝ)
    (x : E → ℝ) :
    q (G.link h F) M x x = q (G.link h F) M
      (fun j => if j ∈ F then 0 else x j) (fun j => if j ∈ F then 0 else x j) := by
  refine sum_congr rfl fun i hi => ?_
  simp only [ite_eq_right (G.mem_link.mp hi).1, mv_cut G h F M x i]


variable (hb : G.Bounded) (hs : G.Simple h) (hf : G.Valid h F)
include hb hs hf

private theorem rotate (hc : F.card + L.length + 4 = Fintype.card V)
    {x a : E → ℝ} (hx : ∀ i ∈ F, x i = 0) {p : V → ℝ}
    (hp : ∀ i ∈ F, a i + G.grad p i = 0) :
    G.degree h F (x :: x :: a :: L) =
      ∑ i ∈ G.link h F, (a i + G.grad p i) * G.degree h (insert i F) (x :: x :: L) := by
  have hc' (z : E → ℝ) : F.card + (z :: L).length + 3 = Fintype.card V := by
    simp only [List.length_cons]; omega
  have hc'' (z z' : E → ℝ) : F.card + (z :: z' :: L).length + 2 = Fintype.card V := by
    simp only [List.length_cons]; omega
  rw [← degree_at hb hs hf (hc'' x x) hp, degree_swap hb hs hf (hc' x) a x,
    degree_expand hb hs hf (hc'' x a) hx, degree_expand hb hs hf (hc'' a x) hx]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hin, hiv⟩ := G.mem_link.mp hi
  rw [degree_swap (L := L) hb hs hiv (by rw [card_insert_of_notMem hin]; omega) x a]

private theorem normalize (hc : F.card + L.length + 3 = Fintype.card V) (x y : E → ℝ) :
    G.degree h F (G.normAt F x :: G.normAt F y :: L) = G.degree h F (x :: y :: L) := by
  have ht (z z' : E → ℝ) : G.degree h F (G.normAt F z :: z' :: L) =
      G.degree h F (z :: z' :: L) :=
    degree_translate (L := z' :: L) hb hs hf (by simp only [List.length_cons]; omega)
      z (G.adjust F z)
  rw [ht, degree_swap hb hs hf hc, ht, degree_swap hb hs hf hc]


private theorem step (hc : F.card + L.length + 4 = Fintype.card V)
    (a : E → ℝ) (ha : ∀ b ∈ a :: L, ∀ D, F ⊆ D → G.Valid h D → G.Strict b D)
    (M : E → E → ℝ)
    (hsym : ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, M i j = M j i)
    (hoff : ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, i ≠ j → 0 ≤ M i j)
    (hadj : ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, i ≠ j →
      G.Valid h (insert i (insert j F)) → 0 < M i j)
    (hmv : ∀ i ∈ G.link h F, ∀ x : E → ℝ, (∀ j ∈ F, x j = 0) →
      mv (G.link h F) M x i = G.degree h (insert i F) (x :: a :: L))
    (hquad : ∀ x : E → ℝ, (∀ j ∈ F, x j = 0) →
      q (G.link h F) M x x = G.degree h F (x :: x :: a :: L))
    (ih : ∀ i ∈ G.link h F, ∀ x : E → ℝ, 0 < G.degree h (insert i F) (a :: a :: L) →
      G.degree h (insert i F) (x :: x :: L) * G.degree h (insert i F) (a :: a :: L) ≤
        G.degree h (insert i F) (x :: a :: L)^2)
    (x y : E → ℝ) (hy : 0 < q (G.link h F) M y y) :
    q (G.link h F) M x x * q (G.link h F) M y y ≤ q (G.link h F) M x y ^ 2 := by
  obtain ⟨p,hpos,hp⟩ := ha a (by simp) F (Subset.refl _) hf
  let c := a + G.grad p
  have hcpos (i : E) (hi : i ∈ G.link h F) : 0 < c i := hpos i (G.mem_link.mp hi).1
  have hconn (u : E → ℝ) (hu : ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, 0 < M i j → u i = u j) :
      ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, u i = u j :=
    link_connected hb hs hf (by omega) u
      (fun i hi j hj hne hv => hu i hi j hj (hadj i hi j hj hne hv))
  have hval (i : E) (hi : i ∈ G.link h F) :
      mv (G.link h F) M c i = G.degree h (insert i F) (a :: a :: L) := by
    obtain ⟨hin,hiv⟩ := G.mem_link.mp hi
    rw [hmv i hi c hp]
    exact degree_translate (L := a :: L) hb hs hiv
      (by rw [card_insert_of_notMem hin, List.length_cons]; omega) a p
  have hdeg (i : E) (hi : i ∈ G.link h F) :
      0 < G.degree h (insert i F) (a :: a :: L) := by
    obtain ⟨hin,hiv⟩ := G.mem_link.mp hi
    refine degree_pos hb hs hiv ?_ ?_
    · simp only [card_insert_of_notMem hin, List.length_cons]
      omega
    intro b hb' D hd
    exact ha b (by simpa using hb') D ((subset_insert i F).trans hd)
  have hm (i : E) (hi : i ∈ G.link h F) : 0 < mv (G.link h F) M c i := by
    rw [hval i hi]; exact hdeg i hi
  refine reverse_cauchy hsym
    (local_hyperbolicity _ M c hsym hcpos hoff hconn hm ?_) x y hy
  intro z
  let u (i : E) := if i ∈ F then (0 : ℝ) else z i
  have hu (i : E) (hi : i ∈ F) : u i = 0 := by simp [u, hi]
  rw [q_cut G h F M z, hquad u hu, rotate hb hs hf hc hu hp]
  refine sum_le_sum fun i hi => ?_
  rw [hval i hi, mv_cut G h F M z, hmv i hi u hu, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (hdeg i hi)).mpr (ih i hi u (hdeg i hi)))
    (hcpos i hi).le


private theorem lift_form (hc : F.card + L.length + 3 = Fintype.card V)
    (ha : ∀ a ∈ L, ∀ D, F ⊆ D → G.Valid h D → G.Strict a D)
    (M : E → E → ℝ)
    (hsym : ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, M i j = M j i)
    (hval : ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, i ≠ j →
      M i j = if G.Valid h (insert i (insert j F)) then G.degree h (insert i (insert j F)) L else 0)
    (hkill : ∀ p, G.Free F p → ∀ i ∈ G.link h F, mv (G.link h F) M (G.grad p) i = 0)
    (hmv : ∀ i ∈ G.link h F, ∀ x : E → ℝ, (∀ j ∈ F, x j = 0) →
      mv (G.link h F) M x i = G.degree h (insert i F) (x :: L))
    (hquad : ∀ x y : E → ℝ, (∀ j ∈ F, x j = 0) → (∀ j ∈ F, y j = 0) →
      q (G.link h F) M x y = G.degree h F (x :: y :: L))
    (ih : ∀ a l, L = a :: l → ∀ i ∈ G.link h F, ∀ x : E → ℝ,
      0 < G.degree h (insert i F) (a :: a :: l) →
      G.degree h (insert i F) (x :: x :: l) * G.degree h (insert i F) (a :: a :: l) ≤
        G.degree h (insert i F) (x :: a :: l)^2)
    (x y : E → ℝ) (hy : 0 < G.degree h F (y :: y :: L)) :
    G.degree h F (x :: x :: L) * G.degree h F (y :: y :: L) ≤
      G.degree h F (x :: y :: L)^2 := by
  have hadj (i : E) (hi : i ∈ G.link h F) (j : E) (hj : j ∈ G.link h F) (hne : i ≠ j)
      (hij : G.Valid h (insert i (insert j F))) : 0 < M i j := by
    rw [hval i hi j hj hne, ite_eq_left hij]
    have hi' : i ∉ insert j F := by simp [hne, (G.mem_link.mp hi).1]
    refine degree_pos hb hs hij ?_ ?_
    · rw [card_insert_of_notMem hi', card_insert_of_notMem (G.mem_link.mp hj).1]
      omega
    intro b hb' D hd
    exact ha b hb' D ((subset_insert j F).trans ((subset_insert i _).trans hd))
  have hzero (i : E) (hi : i ∈ G.link h F) (j : E) (hj : j ∈ G.link h F) (hne : i ≠ j)
      (hij : ¬ G.Valid h (insert i (insert j F))) : M i j = 0 := by
    rw [hval i hi j hj hne, ite_eq_right hij]
  have hoff (i : E) (hi : i ∈ G.link h F) (j : E) (hj : j ∈ G.link h F) (hne : i ≠ j) :
      0 ≤ M i j := by
    by_cases hij : G.Valid h (insert i (insert j F))
    · exact (hadj i hi j hj hne hij).le
    exact (hzero i hi j hj hne hij).ge
  have he (u v : E → ℝ) :
      q (G.link h F) M (G.normAt F u) (G.normAt F v) = G.degree h F (u :: v :: L) :=
    (hquad _ _ (normAt_zero hs hf u) (normAt_zero hs hf v)).trans (normalize hb hs hf hc u v)
  rw [← he y y] at hy
  rw [← he x x, ← he y y, ← he x y]
  cases L with
  | nil => exact plane_hyperbolicity hb hs hf hc M hsym hoff hzero hkill _ _ hy
  | cons a l =>
    refine step (L := l) hb hs hf ?_ a ha M hsym hoff hadj hmv
      (fun z hz => hquad z z hz hz) (ih a l rfl) _ _ hy
    simp only [List.length_cons] at hc
    omega

end AF

/-- **Alexandrov–Fenchel inequality for network degrees.** The entries
common to the three degrees can be any list of ample support vectors.
The two variable entries need no positivity assumptions except for the
square of the reference vector. -/
theorem degree_af (hb : G.Bounded) (hs : G.Simple h) (hf : G.Valid h F)
    (L : List (E → ℝ)) (hc : F.card + L.length + 3 = Fintype.card V)
    (ha : ∀ a ∈ L, ∀ D, F ⊆ D → G.Valid h D → G.Strict a D) (x y : E → ℝ) (hy : 0 < G.degree h F (y :: y :: L)) :
    G.degree h F (x :: x :: L) * G.degree h F (y :: y :: L) ≤
      G.degree h F (x :: y :: L)^2 := by
  induction L generalizing F x y
  all_goals
    refine AF.lift_form hb hs hf hc ha (G.mat h F _)
      (fun _ hi _ hj => mat_comm hb hs hf hc hi hj)
      (fun _ hi _ hj hne => mat_val hb hs hf hc hi hj hne)
      (fun _ hp _ hi => mat_grad hb hs hf hc hp hi)
      (fun _ hi _ hz => mv_mat hb hs hf hc hi hz)
      (fun _ _ hu hv => q_mat hb hs hf hc hu hv) ?_ x y hy
  case nil =>
    intro a l e
    contradiction
  case cons a l ih =>
    intro b t e i hi z hz
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    obtain ⟨hin,hiv⟩ := G.mem_link.mp hi
    refine ih hiv ?_ ?_ z _ hz
    · rw [card_insert_of_notMem hin]
      rw [List.length_cons] at hc
      omega
    · intro p hp D hd
      exact ha p (List.mem_cons_of_mem _ hp) D ((subset_insert i F).trans hd)

end TopComb.Network
