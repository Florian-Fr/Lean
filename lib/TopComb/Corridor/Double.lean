module

public import TopComb.Corridor.Assembly
public import TopComb.Corridor.Windows
public import TopComb.Corridor.Upper

/-! # Pseudomanifolds without boundary, arXiv:1603.06238 -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Theorem 1.6** of arXiv:1603.06238, in positive dimension. The colored
complex has exactly twice as many vertices, with no unused vertices. -/
theorem double (hd : 2 ≤ d) (K : Set (Finset V)) (hs : Pure K d) (hc : (dual K).Connected) :
    ∃ P : Set (Finset (V × Bool)), Closed P d ∧ (dual K).diam + 2 ≤ (dual P).diam := by
  obtain ⟨F,hF⟩ := extract hc hs.1
  obtain ⟨L,G,hl,hg,hv⟩ := full hF hd
  obtain ⟨B,hb,hv⟩ := assembly hg hd hv
  exact ⟨_,hb.closed hv,(Nat.add_le_add_right hl _).trans hb.diameter⟩

/-- **Corollary 1.7** of arXiv:1603.06238, in positive dimension. For
arbitrarily large `m`, the vertex count is `2(d+2)m`. -/
theorem pseudo_diameter (hd : 2 ≤ d) (n : ℕ) :
    ∃ m > n, ∃ P : Set (Finset ((Fin (d+2) × Fin m) × Bool)),
      Closed P d ∧ (2*(d+2)*m)^(d-1) ≤ (2*(d+2))^(d-1) * (dual P).diam := by
  obtain ⟨m,hm,K,hk,hc,hl⟩ := pure_diameter hd n
  obtain ⟨P,hp,he⟩ := double hd K hk hc
  refine ⟨m,hm,P,hp,?_⟩
  rw [mul_assoc 2, mul_pow 2, mul_pow 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (hl.trans (Nat.mul_le_mul_left _ (by omega)))

/-- The rank-one case of Theorem 1.2. The bound after subtraction of three
is nonpositive and the dual graph is complete. -/
theorem singletons (n : ℕ) :
    ∃ m > n, ∃ K : Set (Finset (Fin m)), Pure K 1 ∧ (dual K).Connected ∧
      m^(1-1) ≤ (1+2)^(1-1) * ((dual K).diam + 3) := by
  let K : Set (Finset (Fin (n+1))) := {A | #A = 1}
  have : Nonempty K := ⟨⟨{0},card_singleton _⟩⟩
  refine ⟨_,Nat.lt_succ_self n,K,⟨fun _ h => h,fun i => ⟨{i},card_singleton _,by simp⟩⟩,
    ⟨fun A B => ?_⟩,by simp⟩
  apply reachable
  obtain ⟨i,hi⟩ := card_eq_one.mp A.property
  obtain ⟨j,hj⟩ := card_eq_one.mp B.property
  rw [hi,hj]
  exact ⟨i,by simp,j,by simp,by simp⟩

end TopComb.Corridor
