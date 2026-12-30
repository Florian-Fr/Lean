module

public import TopComb.Convex.NetworkPlaneBasis
public import TopComb.Convex.NetworkPlaneForm
import Mathlib.Tactic.Linarith

/-!
# Hyperbolicity on two-dimensional network faces

Fix a facet `e` with normal `(0,1)` in the coordinates of the two
indicator potentials. Consider a pair of incident facets whose first
coordinates have opposite signs. Their normals cannot sum to zero or
to the normal of another facet. Their only possible sum is `(0,-1)`.
If the facet opposite `e` exists, such a pair is therefore impossible.
Otherwise there is at most one such pair. In either case three coordinate
conditions suffice for the quadratic form to be nonpositive. Two of the
conditions are accounted for by the gradients in the kernel.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.Network

variable {V E : Type*} [Fintype E] {G : Network V E} {h : E → ℝ} {F : Finset E}

namespace Plane

variable {e i j : E} (B : Basis G F e) (hs : G.Simple h) (he : e ∈ G.link h F)
include hs he

private theorem crossing (hi : i ∈ G.link h F) (hj : j ∈ G.link h F)
    (hij : G.Valid h (insert i (insert j F)))
    (hp : 0 < G.grad B.u i) (hn : G.grad B.u j < 0) :
    G.grad B.u i = 1 ∧ G.grad B.v i = -1 ∧ G.grad B.u j = -1 ∧ G.grad B.v j = 0 := by
  have hi' : G.grad B.u i = 1 ∧ (G.grad B.v i = 0 ∨ G.grad B.v i = -1) := by
    rcases B.dirs i with h|h|h
    · linarith only [h.1, hp]
    · exact h
    · linarith only [h.1, hp]
  have hj' : G.grad B.u j = -1 ∧ (G.grad B.v j = 0 ∨ G.grad B.v j = 1) := by
    rcases B.dirs j with h|h|h
    · linarith only [h.1, hn]
    · linarith only [h.1, hn]
    · exact h
  have h₁ := not_opposite B hs hi hj hij (by linarith only [hi'.1, hj'.1])
  have h₂ := not_sum B hs hi hj he hij (by linarith only [hi'.1, hj'.1, B.ue])
  refine ⟨hi'.1, ?_, hj'.1, ?_⟩
  · rcases hi'.2 with hi₀|hi₀
    · rcases hj'.2 with hj₀|hj₀
      · exact (h₁ (by rw [hi₀, hj₀, add_zero])).elim
      · exact (h₂ (by rw [hi₀, hj₀, zero_add, B.ve])).elim
    exact hi₀
  · rcases hj'.2 with hj₀|hj₀
    · exact hj₀
    rcases hi'.2 with hi₀|hi₀
    · exact (h₂ (by rw [hi₀, hj₀, zero_add, B.ve])).elim
    exact (h₁ (by rw [hi₀, hj₀, neg_add_cancel])).elim

private theorem opposite (hi : i ∈ G.link h F) (hne : i ≠ e) (hu : G.grad B.u i = 0) :
    G.grad B.v i = -1 := by
  rcases B.dirs i with h|h|h
  · rcases h.2 with z|o|n
    · exact (nonzero B hs hi hu z).elim
    · exact (hne (same B hs hi he (hu.trans B.ue.symm) (o.trans B.ve.symm))).elim
    · exact n
  · linarith only [h.1, hu]
  · linarith only [h.1, hu]

omit he in
private theorem select (a b : ℝ) (ha : a ≠ 0) :
    ∃ i, (i = e ∨ G.grad B.u i ≠ 0) ∧
      ∀ j ∈ G.link h F, G.grad B.u j = a → G.grad B.v j = b → j = i := by
  by_cases hm : ∃ i ∈ G.link h F, G.grad B.u i = a ∧ G.grad B.v i = b
  · obtain ⟨i,hi,hu,hv⟩ := hm
    refine ⟨i, .inr (hu.trans_ne ha), fun j hj h₁ h₂ => ?_⟩
    exact same B hs hj hi (h₁.trans hu.symm) (h₂.trans hv.symm)
  exact ⟨e, .inl rfl, fun j hj h₁ h₂ => (hm ⟨j,hj,h₁,h₂⟩).elim⟩

private theorem cuts :
    ∃ i j, (i = e ∨ G.grad B.u i ≠ 0) ∧
      (∀ k ∈ G.link h F, G.grad B.u k = 0 → k = e ∨ k = j) ∧
      ∀ k ∈ G.link h F, ∀ l ∈ G.link h F,
        G.Valid h (insert k (insert l F)) → 0 < G.grad B.u k → G.grad B.u l < 0 →
        k = i ∧ l = j := by
  by_cases ho : ∃ j ∈ G.link h F, j ≠ e ∧ G.grad B.u j = 0
  · obtain ⟨j,hj,hje,hju⟩ := ho
    have hjv := opposite B hs he hj hje hju
    refine ⟨e,j,.inl rfl,?_,?_⟩
    · intro k hk hku
      by_cases hke : k = e
      · exact .inl hke
      exact .inr (same B hs hk hj (hku.trans hju.symm)
        ((opposite B hs he hk hke hku).trans hjv.symm))
    · intro k hk l hl hkl hp hn
      obtain ⟨hku,hkv,hlu,hlv⟩ := crossing B hs he hk hl hkl hp hn
      exact (not_sum B hs hk hl hj hkl (by linarith only [hku,hlu,hju])
        (by linarith only [hkv,hlv,hjv])).elim
  obtain ⟨i,hi,hi'⟩ := select B hs 1 (-1) one_ne_zero
  obtain ⟨j,_,hj'⟩ := select B hs (-1) 0 (neg_ne_zero.mpr one_ne_zero)
  refine ⟨i,j,hi,?_,?_⟩
  · intro k hk hku
    left
    by_contra hke
    exact ho ⟨k,hk,hke,hku⟩
  · intro k hk l hl hkl hp hn
    obtain ⟨hku,hkv,hlu,hlv⟩ := crossing B hs he hk hl hkl hp hn
    exact ⟨hi' k hk hku hkv, hj' l hl hlu hlv⟩

end Plane

open Plane in
/-- Hyperbolicity in dimension two for a matrix supported on incident
facets and annihilating the free gradients of the face. -/
theorem plane_hyperbolicity [Fintype V] (_hb : G.Bounded) (hs : G.Simple h)
    (_hf : G.Valid h F) (hc : F.card + 3 = Fintype.card V) (M : E → E → ℝ)
    (hsym : ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, M i j = M j i)
    (hoff : ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, i ≠ j → 0 ≤ M i j)
    (hzero : ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, i ≠ j →
      ¬ G.Valid h (insert i (insert j F)) → M i j = 0)
    (hkill : ∀ p, G.Free F p → ∀ i ∈ G.link h F, mv (G.link h F) M (G.grad p) i = 0)
    (x y : E → ℝ) (hy : 0 < q (G.link h F) M y y) :
    q (G.link h F) M x x * q (G.link h F) M y y ≤ q (G.link h F) M x y ^ 2 := by
  have hn : (G.link h F).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    simp [q, hn] at hy
  obtain ⟨e,he⟩ := hn
  obtain ⟨B⟩ := basis_exists hs hc he
  obtain ⟨i,j,hi,hz,hc⟩ := cuts B hs he
  refine form_hyperbolic (j := j) hsym (hkill _ B.hu) (hkill _ B.hv) B.ue B.ve hi ?_ x y hy
  intro z ze zi zj
  refine form_nonpos hsym (hkill _ B.hu) z ?_ ?_
  · intro k hk hku
    rcases hz k hk hku with rfl|rfl
    · exact ze
    · exact zj
  · intro k hk l hl hne hneg
    have hv : G.Valid h (insert k (insert l F)) := by
      by_contra h
      rw [hzero k hk l hl hne h, zero_mul, zero_mul] at hneg
      exact lt_irrefl _ hneg
    rw [mul_assoc] at hneg
    have h₁ := neg_of_mul_neg_right hneg (hoff k hk l hl hne)
    rcases mul_neg_iff.mp h₁ with ⟨hp,hn⟩|⟨hn,hp⟩
    · obtain ⟨rfl,rfl⟩ := hc k hk l hl hv hp hn
      exact ⟨zi,zj⟩
    · rw [insert_comm] at hv
      obtain ⟨rfl,rfl⟩ := hc l hl k hk hv hp hn
      exact ⟨zj,zi⟩

end TopComb.Network
