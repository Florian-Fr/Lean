module

public import TopComb.CubeColorings.RookLabelings
public import TopComb.CubeColorings.CubeChains
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Monotone galleries in the faces of the cube

The maximal simplices of the Freudenthal subdivision of a face `F` of the cube are given by the
orders of the free coordinates of `F`: the vertices of the simplex are the vertices of the monotone
path from the lowest to the highest vertex of `F` that changes the free coordinates in this order.

## Main definitions

* `TopComb.CubeColorings.faceOrders`: the orders of the free coordinates of a face;
* `TopComb.CubeColorings.gallery`: the monotone path.

## Main results

* `TopComb.CubeColorings.adj_gallery`: consecutive vertices of a gallery are adjacent.
* `TopComb.CubeColorings.sum_faceOrders_facets`: the sum over all facets of the simplices of `F` is,
  modulo two, the sum over all simplices of the facets of `F`; this is equation (2) in Section 5 of
  arXiv:2607.19276.
* `TopComb.CubeColorings.sum_faceOrders_antipode`: the antipode reverses the galleries, equation (3)
  there.
-/

@[expose] public section

namespace TopComb.CubeColorings

open Finset Function

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- The monotone path in the face `F` for the sequence `c` of coordinates: the free coordinates in
the vertex `t` are `1` if they are among the first `t` terms of `c`. -/
def gallery (F : CubeFace ι) (c : Fin n → ι) (t : Fin (n + 1)) : ι → Bool := fun i =>
  (F i).getD (decide (∃ s : Fin n, s.1 < t.1 ∧ c s = i))

/-- The orders of the free coordinates of the face `F`: injective sequences with these terms. -/
def faceOrders [Fintype ι] (n : ℕ) (F : CubeFace ι) : Finset (Fin n → ι) :=
  univ.filter fun c => Injective c ∧ ∀ i, F i = none ↔ i ∈ Set.range c

theorem mem_faceOrders [Fintype ι] {F : CubeFace ι} {c : Fin n → ι} :
    c ∈ faceOrders n F ↔ Injective c ∧ ∀ i, F i = none ↔ i ∈ Set.range c := by
  simp [faceOrders]

theorem gallery_of_some {F : CubeFace ι} {c : Fin n → ι} {i : ι} {b : Bool} (h : F i = some b)
    (t : Fin (n + 1)) : gallery F c t i = b := by
  rw [gallery, h, Option.getD_some]

theorem gallery_apply [Fintype ι] {F : CubeFace ι} {c : Fin n → ι} (hc : c ∈ faceOrders n F)
    (t : Fin (n + 1)) (s : Fin n) : gallery F c t (c s) = decide (s.1 < t.1) := by
  rw [gallery, ((mem_faceOrders.1 hc).2 (c s)).2 ⟨s, rfl⟩, Option.getD_none, decide_eq_decide]
  exact ⟨fun ⟨s', h, hs⟩ => (mem_faceOrders.1 hc).1 hs ▸ h, fun h => ⟨s, h, rfl⟩⟩

/-- **Consecutive vertices of a gallery are adjacent** in the cube. -/
theorem adj_gallery [Fintype ι] {F : CubeFace ι} {c : Fin n → ι} (hc : c ∈ faceOrders n F)
    (s : Fin n) : (cubeGraph ι).Adj (gallery F c s.castSucc) (gallery F c s.succ) := by
  refine ⟨c s, ?_, fun i hi => ?_⟩
  · simp [gallery_apply hc]
  · rcases h : F i with _ | b
    · obtain ⟨s', rfl⟩ := ((mem_faceOrders.1 hc).2 i).1 h
      simp only [ne_eq, gallery_apply hc, decide_eq_decide, Fin.val_castSucc, Fin.val_succ] at hi
      refine congrArg c (Fin.ext ?_)
      omega
    · exact (hi ((gallery_of_some h _).trans (gallery_of_some h _).symm)).elim

variable [Fintype ι]

/-! ### Facets of the simplices -/

/-- Orders of `F` with a given first term `k` are the orders of the facet with `k` fixed to `1`. -/
theorem cons_mem_faceOrders {F : CubeFace ι} {k : ι} {c : Fin n → ι} {b : Bool} :
    (Fin.cons k c : Fin (n + 1) → ι) ∈ faceOrders (n + 1) F ↔
      F k = none ∧ c ∈ faceOrders n (update F k (some b)) := by
  rw [mem_faceOrders, mem_faceOrders, Fin.cons_injective_iff, Fin.range_cons]
  constructor
  · rintro ⟨⟨hk, hc⟩, h⟩
    refine ⟨(h k).2 (Set.mem_insert _ _), hc, fun i => ?_⟩
    by_cases hi : i = k
    · subst hi
      simpa using hk
    · rw [update_of_ne hi, h i, Set.mem_insert_iff, or_iff_right hi]
  · rintro ⟨hk, hc, h⟩
    refine ⟨⟨fun hk' => by simpa using (h k).2 hk', hc⟩, fun i => ?_⟩
    by_cases hi : i = k
    · subst hi
      simpa using hk
    · rw [Set.mem_insert_iff, or_iff_right hi, ← h i, update_of_ne hi]

omit [Fintype ι] in
theorem gallery_cons_succ {F : CubeFace ι} {k : ι} {c : Fin n → ι} (hk : F k = none)
    (t : Fin (n + 1)) :
    gallery F (Fin.cons k c : Fin (n + 1) → ι) t.succ = gallery (update F k (some true)) c t := by
  funext i
  by_cases hi : i = k
  · subst hi
    rw [gallery_of_some (update_self _ _ _), gallery, hk, Option.getD_none, decide_eq_true_iff]
    exact ⟨0, by simp, rfl⟩
  · rw [gallery, gallery, update_of_ne hi]
    congr 2
    rw [Fin.exists_fin_succ]
    simp [Ne.symm hi]

theorem snoc_mem_faceOrders {F : CubeFace ι} {k : ι} {c : Fin n → ι} {b : Bool} :
    (Fin.snoc c k : Fin (n + 1) → ι) ∈ faceOrders (n + 1) F ↔
      F k = none ∧ c ∈ faceOrders n (update F k (some b)) := by
  rw [← cons_mem_faceOrders, mem_faceOrders, mem_faceOrders, Fin.cons_injective_iff,
    Fin.snoc_injective_iff, Fin.range_cons, Fin.range_snoc, and_comm (a := Injective c)]

theorem gallery_snoc_castSucc {F : CubeFace ι} {k : ι} {c : Fin n → ι} (hk : F k = none)
    (hc : (Fin.snoc c k : Fin (n + 1) → ι) ∈ faceOrders (n + 1) F) (t : Fin (n + 1)) :
    gallery F (Fin.snoc c k : Fin (n + 1) → ι) t.castSucc =
      gallery (update F k (some false)) c t := by
  funext i
  by_cases hi : i = k
  · subst hi
    have h1 := gallery_apply hc t.castSucc (Fin.last n)
    rw [Fin.snoc_last] at h1
    rw [gallery_of_some (update_self _ _ _), h1]
    simpa using Nat.lt_succ_iff.1 t.2
  · rw [gallery, gallery, update_of_ne hi]
    congr 2
    rw [Fin.exists_fin_succ']
    simp [Ne.symm hi]

omit [Fintype ι] in
/-- Exchanging two consecutive terms of an order changes only one vertex of the gallery. -/
theorem gallery_comp_swap {F : CubeFace ι} {c : Fin (n + 1) → ι} (r : Fin n) {t : Fin (n + 2)}
    (ht : t.1 ≠ r.1 + 1) :
    gallery F (c ∘ Equiv.swap r.castSucc r.succ) t = gallery F c t := by
  have h : ∀ s : Fin (n + 1), (Equiv.swap r.castSucc r.succ s).1 < t.1 ↔ s.1 < t.1 := by
    intro s
    rcases eq_or_ne s r.castSucc with rfl | h1
    · rw [Equiv.swap_apply_left, Fin.val_succ, Fin.val_castSucc]
      omega
    · rcases eq_or_ne s r.succ with rfl | h2
      · rw [Equiv.swap_apply_right, Fin.val_succ, Fin.val_castSucc]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  funext i
  rw [gallery, gallery]
  congr 2
  refine propext ((Equiv.swap r.castSucc r.succ).exists_congr fun s => ?_)
  rw [h s, comp_apply]

theorem comp_mem_faceOrders {F : CubeFace ι} {c : Fin n → ι} (hc : c ∈ faceOrders n F)
    (e : Equiv.Perm (Fin n)) : c ∘ e ∈ faceOrders n F := by
  rw [mem_faceOrders] at hc ⊢
  exact ⟨hc.1.comp e.injective, fun i => by rw [hc.2 i, e.surjective.range_comp]⟩

variable {M : Type*} [AddCommGroup M]

/-- The facets of the simplices of `F` without the lowest vertex. -/
theorem sum_faceOrders_succ (F : CubeFace ι) (g : (Fin (n + 1) → ι → Bool) → M) :
    ∑ c ∈ faceOrders (n + 1) F, g (gallery F c ∘ Fin.succ) =
      ∑ k with F k = none, ∑ c ∈ faceOrders n (update F k (some true)),
        g (gallery (update F k (some true)) c) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun c _ => ⟨c 0, Fin.tail c⟩) (fun p _ => Fin.cons p.1 p.2)
    (fun c hc => ?_) (fun p hp => ?_) (fun c _ => Fin.cons_self_tail c)
    (fun p _ => by simp) fun c hc => ?_
  · rw [← Fin.cons_self_tail c] at hc
    have h := (cons_mem_faceOrders (b := true)).1 hc
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, h.1⟩, h.2⟩
  · have h := mem_sigma.1 hp
    exact (cons_mem_faceOrders (b := true)).2 ⟨(mem_filter.1 h.1).2, h.2⟩
  · rw [← Fin.cons_self_tail c] at hc
    have h := (cons_mem_faceOrders (b := true)).1 hc
    refine congrArg g (funext fun t => ?_)
    rw [← gallery_cons_succ h.1, Fin.cons_self_tail, comp_apply]

/-- The facets of the simplices of `F` without the highest vertex. -/
theorem sum_faceOrders_castSucc (F : CubeFace ι) (g : (Fin (n + 1) → ι → Bool) → M) :
    ∑ c ∈ faceOrders (n + 1) F, g (gallery F c ∘ Fin.castSucc) =
      ∑ k with F k = none, ∑ c ∈ faceOrders n (update F k (some false)),
        g (gallery (update F k (some false)) c) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun c _ => ⟨c (Fin.last n), Fin.init c⟩)
    (fun p _ => (Fin.snoc p.2 p.1 : Fin (n + 1) → ι)) (fun c hc => ?_) (fun p hp => ?_)
    (fun c _ => Fin.snoc_init_self c) (fun p _ => by simp) fun c hc => ?_
  · rw [← Fin.snoc_init_self c] at hc
    have h := (snoc_mem_faceOrders (b := false)).1 hc
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, h.1⟩, h.2⟩
  · have h := mem_sigma.1 hp
    exact (snoc_mem_faceOrders (b := false)).2 ⟨(mem_filter.1 h.1).2, h.2⟩
  · rw [← Fin.snoc_init_self c] at hc
    have h := (snoc_mem_faceOrders (b := false)).1 hc
    refine congrArg g (funext fun t => ?_)
    rw [← gallery_snoc_castSucc h.1 hc, Fin.snoc_init_self, comp_apply]

variable [Module (ZMod 2) M]

/-- The interior facets of the simplices of `F` occur in pairs. -/
theorem sum_faceOrders_interior (F : CubeFace ι) (g : (Fin (n + 1) → ι → Bool) → M) (r : Fin n) :
    ∑ c ∈ faceOrders (n + 1) F, g (gallery F c ∘ r.castSucc.succ.succAbove) = 0 := by
  refine Finset.sum_involution (fun c _ => c ∘ Equiv.swap r.castSucc r.succ) (fun c hc => ?_)
    (fun c hc _ h => ?_) (fun c hc => comp_mem_faceOrders hc _) fun c _ => ?_
  · have h : gallery F (c ∘ Equiv.swap r.castSucc r.succ) ∘ r.castSucc.succ.succAbove =
        gallery F c ∘ r.castSucc.succ.succAbove := funext fun t => gallery_comp_swap r fun ht =>
      Fin.succAbove_ne r.castSucc.succ t (Fin.ext (by simpa using ht))
    rw [h, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
  · have h1 := (mem_faceOrders.1 hc).1 (congrFun h r.castSucc)
    rw [Equiv.swap_apply_left] at h1
    exact absurd h1 Fin.castSucc_lt_succ.ne'
  · funext s
    simp

/-- **The facets of the simplices of a face.** The sum of the values of a function on all facets of
the maximal simplices of the face `F` is the sum of its values on the maximal simplices of the
facets of `F`; the other facets occur in pairs. -/
theorem sum_faceOrders_facets (F : CubeFace ι) (g : (Fin (n + 1) → ι → Bool) → M) :
    ∑ c ∈ faceOrders (n + 1) F, ∑ i : Fin (n + 2), g (gallery F c ∘ i.succAbove) =
      ∑ k with F k = none, ∑ b : Bool, ∑ c ∈ faceOrders n (update F k (some b)),
        g (gallery (update F k (some b)) c) := by
  have h : ∀ c : Fin (n + 1) → ι, ∑ i : Fin (n + 2), g (gallery F c ∘ i.succAbove) =
      g (gallery F c ∘ Fin.succ) + (∑ r : Fin n, g (gallery F c ∘ r.castSucc.succ.succAbove) +
        g (gallery F c ∘ Fin.castSucc)) := fun c => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, Fin.succAbove_zero,
      Fin.succAbove_last]
  simp only [h, Finset.sum_add_distrib, Fintype.sum_bool]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun r _ => sum_faceOrders_interior F g r, zero_add,
    sum_faceOrders_succ, sum_faceOrders_castSucc]

omit [Module (ZMod 2) M] in
/-- **The antipode reverses the galleries.** -/
theorem sum_faceOrders_antipode (F : CubeFace ι) (g : (Fin (n + 1) → ι → Bool) → M) :
    ∑ c ∈ faceOrders n F.antipode, g (gallery F.antipode c) =
      ∑ c ∈ faceOrders n F, g fun t => antipode (gallery F c t.rev) := by
  have hmem : ∀ c : Fin n → ι, c ∈ faceOrders n F.antipode ↔ c ∈ faceOrders n F := fun c => by
    simp [mem_faceOrders, CubeFace.antipode]
  have hrev : ∀ c : Fin n → ι, (c ∘ Fin.rev) ∘ Fin.rev = c := fun c => by
    funext s
    simp
  refine Finset.sum_bij' (fun c _ => c ∘ Fin.rev) (fun c _ => c ∘ Fin.rev)
    (fun c hc => comp_mem_faceOrders ((hmem c).1 hc) Fin.revPerm)
    (fun c hc => (hmem _).2 (comp_mem_faceOrders hc Fin.revPerm)) (fun c _ => hrev c)
    (fun c _ => hrev c) fun c hc => ?_
  refine congrArg g (funext fun t => funext fun i => ?_)
  have hc' := comp_mem_faceOrders ((hmem c).1 hc) Fin.revPerm
  rcases h : F i with _ | b
  · obtain ⟨s, rfl⟩ := ((mem_faceOrders.1 ((hmem c).1 hc)).2 i).1 h
    have h1 := gallery_apply hc' t.rev s.rev
    simp only [comp_apply, Fin.revPerm_apply, Fin.rev_rev] at h1
    rw [gallery_apply hc, antipode_apply]
    refine Eq.trans ?_ (congrArg (!·) h1).symm
    rw [← decide_not, decide_eq_decide, Fin.val_rev, Fin.val_rev]
    omega
  · rw [gallery_of_some (b := !b) (by simp [CubeFace.antipode, h]), antipode_apply,
      gallery_of_some h]

end TopComb.CubeColorings
