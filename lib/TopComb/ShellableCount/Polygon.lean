module

public import TopComb.ShellableCount.Net

/-!
# The last facet in a polygon

In a shelling, a facet with two earlier neighbors in a codimension-two star
is its unique last facet. This follows by counting edges in the induced graph.
-/

@[expose] public section

open Finset TopComb.SphereReconstruction

namespace TopComb.ShellableCount.Net

variable {d : ℕ} {V : Type} (A : Net V d) {u v w : V}

/-- The last facet in a star. -/
def High (v : V) (R : Finset ℕ) : Prop :=
  R ⊆ A.face v ∧ ∀ x, R ⊆ A.face x → A.rank x ≤ A.rank v

theorem High.unique {A : Net V d} {R : Finset ℕ} (hv : A.High v R) (hw : A.High w R) :
    v = w :=
  A.shell.1 ((hw.2 _ hv.1).antisymm (hv.2 _ hw.1))

/-- Two incident edges to earlier neighbors give a star with this facet last. -/
theorem shared_high [Finite V] (hu : A.graph.Adj v u) (hw : A.graph.Adj v w)
    (hne : u ≠ w) (hru : A.rank u < A.rank v) (hrw : A.rank w < A.rank v) :
    ∃ R, R ⊆ A.face u ∧ R ⊆ A.face w ∧ A.High v R := by
  classical
  obtain ⟨R,hv,hn⟩ := A.valid.exists_star_frame v {u,w}
    (Set.insert_subset hu (Set.singleton_subset_iff.mpr hw))
  have hu' : u ∈ star A.face R :=
    ((Set.ext_iff.mp hn u).mpr (Set.mem_insert _ _)).2
  have hw' : w ∈ star A.face R :=
    ((Set.ext_iff.mp hn w).mpr (Set.mem_insert_of_mem _ rfl)).2
  refine ⟨R,hu',hw',hv,?_⟩
  let S := (Set.toFinite (star A.face R)).toFinset
  have mem (x) : x ∈ S ↔ x ∈ star A.face R := Set.Finite.mem_toFinset _
  have hv' := (mem v).mpr hv
  let E (x y : V) : ℕ := if A.graph.Adj x y ∧ A.rank y < A.rank x then 1 else 0
  let cnt (x : V) := ∑ y ∈ S, E x y
  have degree (x : V) (hx : x ∈ S) : cnt x + (∑ y ∈ S, E y x) = 2 := by
    have hcard := A.valid.isStarSystem.regular _ (mem_stars hv) x ((mem x).mp hx) v hv
    rw [hn, Set.ncard_pair hne] at hcard
    have hset : (↑(S.filter (A.graph.Adj x)) : Set V) = A.graph.neighborSet x ∩
        star A.face R := by
      ext y
      simp only [mem_coe, mem_filter, mem, Set.mem_inter_iff, SimpleGraph.mem_neighborSet,
        and_comm]
    unfold cnt
    rw [← sum_add_distrib]
    calc
      _ = ∑ y ∈ S, if A.graph.Adj x y then 1 else 0 := by
        refine sum_congr rfl fun y _ => ?_
        by_cases hxy : A.graph.Adj x y
        · rcases (A.shell.1.ne hxy.ne).lt_or_gt with h | h
          · simp [E,hxy,hxy.symm,h,h.asymm]
          · simp [E,hxy,hxy.symm,h,h.asymm]
        · have hyx : ¬ A.graph.Adj y x := fun e => hxy e.symm
          simp [E,hxy,hyx]
      _ = 2 := by rw [sum_boole, Nat.cast_id, ← Set.ncard_coe_finset, hset, hcard]
  have count : ∑ x ∈ S, cnt x = S.card := by
    have he := sum_congr (s₁ := S) rfl degree
    rw [sum_add_distrib, sum_comm (f := fun x y => E y x), sum_const, smul_eq_mul] at he
    change (∑ x ∈ S, cnt x) + (∑ x ∈ S, cnt x) = S.card * 2 at he
    omega
  have two : 2 ≤ cnt v := by
    have hsub : ({u,w} : Finset V) ⊆ S :=
      insert_subset ((mem u).mpr hu') (singleton_subset_iff.mpr ((mem w).mpr hw'))
    have he := sum_le_sum_of_subset (f := E v) hsub
    rw [sum_pair hne] at he
    simpa [E, hu, hw, hru, hrw, cnt] using he
  obtain ⟨z,hz,hmin⟩ := S.exists_min_image A.rank ⟨v,hv'⟩
  let low (x : V) : ℕ := (if x ≠ z then 1 else 0) + (if x = v then 1 else 0)
  have lb (x : V) (hx : x ∈ S) : low x ≤ cnt x := by
    by_cases hxv : x = v
    · subst x
      simp only [low, ite_true]
      split <;> omega
    by_cases hxz : x = z
    · subst x
      simp [low,hxv]
    obtain ⟨y,hy,hxy,hr⟩ := A.shell.2 _ (mem_stars hv) x ((mem x).mp hx) z
      ((mem z).mp hz) ((hmin x hx).lt_of_ne (A.shell.1.ne (Ne.symm hxz)))
    have he := single_le_sum (f := E x) (fun _ _ => Nat.zero_le _) ((mem y).mpr hy)
    simpa [low,hxz,hxv,E,hxy,hr,cnt] using he
  have exact_count : ∑ x ∈ S, low x = ∑ x ∈ S, cnt x := by
    have hpos := card_pos.mpr (show S.Nonempty from ⟨v,hv'⟩)
    unfold low
    rw [sum_add_distrib, sum_ite_eq' S v (fun _ => (1 : ℕ)), ite_eq_left hv', count]
    rw [sum_boole, Nat.cast_id, filter_ne' S z, card_erase_of_mem hz]
    omega
  obtain ⟨m,hm,hmax⟩ := S.exists_max_image A.rank ⟨v,hv'⟩
  have eq : m = v := by
    by_contra hne'
    have he := degree m hm
    have hzero : ∑ y ∈ S, E y m = 0 :=
      sum_eq_zero (fun y hy => ite_eq_right fun he' => (hmax y hy).not_gt he'.2)
    rw [hzero, ← (sum_eq_sum_iff_of_le lb).mp exact_count m hm] at he
    simp only [low, ite_eq_right hne'] at he
    split at he <;> omega
  subst m
  exact fun x hx => hmax x ((mem x).mpr hx)

end TopComb.ShellableCount.Net
