module

public import TopComb.AbstractConvexity.TverbergCounterexample

/-!
# The Radon number of the space of pairs and triples

This module shows that the convexity space `TopComb.AbstractConvexity.PairTriple.space` of
M. Cho, A. F. Holmsen, A. Jung and H. Liu has Radon number `4`, and states the resulting
counterexample to the partition conjecture of J. Eckhoff.

For the upper bound, let `Q` be a set of four points. If two of them have no common generator `g_e`,
then the hull of these two points contains all points `c_e`, and it meets the hull of the other two
points. Otherwise the four points pairwise have a common generator `g_e`, which is unique, and the
cases are distinguished by the number of points of `Q` in `A`, `B` and `C`.

* `TopComb.AbstractConvexity.PairTriple.radonNumber_two`: the Radon number is `4`.
* `TopComb.AbstractConvexity.exists_radonNumber_eq_four`: for each `t ≥ 3` there is a convexity
  space with `r_2 = 4`, `r_t ≥ 3 t - 1` and at most `11 t⁴` points.

## References

* B. Bukh, *Radon partitions in convexity spaces*, arXiv:1009.2384.
* M. Cho, A. F. Holmsen, A. Jung, H. Liu, *Strong invariants and Tverberg numbers in convexity
  spaces*, arXiv:2607.29403.
-/

@[expose] public section

open Finset

namespace TopComb.AbstractConvexity

/-- Two disjoint subsets of `Q` whose hulls have a common point give a partition of `Q` into two
parts whose hulls have a common point. -/
theorem hasRadonPartition_two_of_mem {X : Type*} {C : Convex.ClosureSpace X} {Q S T : Set X}
    (hS : S ⊆ Q) (hT : T ⊆ Q) (hd : Disjoint S T) {z : X} (hzS : z ∈ C.hull S)
    (hzT : z ∈ C.hull T) : C.HasRadonPartition 2 Q :=
  ((C.hasRadonPartition_two_iff _).2 ⟨S, T, rfl, hd, z, hzS, hzT⟩).mono
    (Set.union_subset hS hT) one_le_two

namespace PairTriple

open Point

variable {n : ℕ}

/-- The point `c_e` is in the hull of a nonempty set if no other generator `g_f` contains the
set. -/
theorem c_mem_hull {S : Set (Point n)} (hS : S.Nonempty) {e : Edge n}
    (h : ∀ f, S ⊆ pairSet f → f = e) : c e ∈ (space n).hull S :=
  (mem_hull hS).2 ⟨h, fun _ _ _ => trivial⟩

/-- If two of four points have no common generator `g_e`, then the hull of these two points meets
the hull of the other two. -/
theorem radon_of_no_common {Q : Set (Point n)} {x y u v : Point n} (hx : x ∈ Q) (hy : y ∈ Q)
    (hu : u ∈ Q) (hv : v ∈ Q) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (hxy : x ≠ y) (h : ∀ e, x ∈ pairSet e → y ∉ pairSet e) : (space n).HasRadonPartition 2 Q := by
  obtain ⟨e₀⟩ : Nonempty (Edge n) := by
    rcases x with i | s | e
    · rcases y with j | s | e
      · have hij : i ≠ j := fun h' => hxy (congrArg a h')
        exact ⟨{i, j}, card_pair hij⟩
      · exact ⟨(exists_eq_b s).choose⟩
      · exact ⟨e⟩
    · exact ⟨(exists_eq_b s).choose⟩
    · exact ⟨e⟩
  obtain ⟨e, he⟩ : ∃ e : Edge n, ∀ f, ({u, v} : Set (Point n)) ⊆ pairSet f → f = e := by
    by_cases h1 : ∃ e : Edge n, u ∈ pairSet e ∧ v ∈ pairSet e
    · obtain ⟨e, h1, h2⟩ := h1
      exact ⟨e, fun f hf => edge_eq_of_mem huv (hf (by simp)) (hf (by simp)) h1 h2⟩
    · exact ⟨e₀, fun f hf => absurd ⟨f, hf (by simp), hf (by simp)⟩ h1⟩
  refine hasRadonPartition_two_of_mem (S := {x, y}) (T := {u, v}) (z := c e)
    (by simp [Set.insert_subset_iff, hx, hy]) (by simp [Set.insert_subset_iff, hu, hv])
    (by simp [hxu, hxv, hyu, hyv, Ne.symm]) (c_mem_hull (by simp) fun f hf => ?_)
    (c_mem_hull (by simp) he)
  exact absurd (hf (by simp)) (h f (hf (by simp)))

/-- If two disjoint pairs of points have the same common generator `g_e`, then their hulls contain
`c_e`. -/
theorem radon_of_common {Q : Set (Point n)} {x y u v : Point n} (hx : x ∈ Q) (hy : y ∈ Q)
    (hu : u ∈ Q) (hv : v ∈ Q) (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (huv : u ≠ v) {e : Edge n} (hxe : x ∈ pairSet e) (hye : y ∈ pairSet e) (hue : u ∈ pairSet e)
    (hve : v ∈ pairSet e) : (space n).HasRadonPartition 2 Q :=
  hasRadonPartition_two_of_mem (S := {x, y}) (T := {u, v}) (z := c e)
    (by simp [Set.insert_subset_iff, hx, hy]) (by simp [Set.insert_subset_iff, hu, hv])
    (by simp [hxu, hxv, hyu, hyv, Ne.symm])
    (c_mem_hull (by simp) fun _ hf => edge_eq_of_mem hxy (hf (by simp)) (hf (by simp)) hxe hye)
    (c_mem_hull (by simp) fun _ hf => edge_eq_of_mem huv (hf (by simp)) (hf (by simp)) hue hve)

/-- The point `b s` is in `g_T` if `T` has a common element with a member of `s`. -/
theorem b_mem_tripleSet_of_mem {s : (disjointGraph n).edgeSet} {e : Edge n} (he : e ∈ s.1)
    {i : Fin n} (hi : i ∈ e.1) {T : Finset (Fin n)} (hT : i ∈ T) : b s ∈ tripleSet T :=
  ⟨e, he, not_disjoint_iff.2 ⟨i, hi, hT⟩⟩

/-- If a point `i` of `A` is an element of the common member `e` of `s` and `s'`, then `b s'` is in
the hull of `i` and `b s`. -/
theorem radon_of_mem_common {Q : Set (Point n)} {i : Fin n} {s s' : (disjointGraph n).edgeSet}
    (hi : a i ∈ Q) (hs : b s ∈ Q) (hs' : b s' ∈ Q) (hss : s ≠ s') {e : Edge n} (he : e ∈ s.1)
    (he' : e ∈ s'.1) (hie : i ∈ e.1) : (space n).HasRadonPartition 2 Q := by
  refine hasRadonPartition_two_of_mem (S := {a i, b s}) (T := {b s'}) (z := b s')
    (by simp [Set.insert_subset_iff, hi, hs]) (by simpa using hs') ?_ ?_
    ((space n).subset_hull _ rfl)
  · rw [Set.disjoint_singleton_right]
    rintro (h | h)
    · simp at h
    · exact hss (by injection h with h; exact h.symm)
  · refine (mem_hull (by simp)).2 ⟨fun f hf => ?_, fun T _ hT => ?_⟩
    · have h : f = e := edge_eq_of_mem (x := a i) (y := b s) (by simp) (hf (by simp))
        (hf (by simp)) hie he
      exact h ▸ he'
    · exact b_mem_tripleSet_of_mem he' hie (hT (Set.mem_insert _ _))

/-- If `i` and `j` are the two elements of a member of `s`, then `b s` is in their hull. -/
theorem b_mem_hull_pair {s : (disjointGraph n).edgeSet} {i j : Fin n} (hij : i ≠ j) {e : Edge n}
    (he : e ∈ s.1) (hi : i ∈ e.1) (hj : j ∈ e.1) : b s ∈ (space n).hull {a i, a j} := by
  refine (mem_hull (by simp)).2 ⟨fun f hf => ?_, fun T _ hT => ?_⟩
  · have h : f = e := edge_eq hij (hf (Set.mem_insert _ _))
      (hf (Set.mem_insert_of_mem _ rfl)) hi hj
    exact h ▸ he
  · exact b_mem_tripleSet_of_mem he hi (hT (Set.mem_insert _ _))

/-- The case of two points of `B` and a point `x` that is not in their common generator `g_e`. -/
theorem radon_of_not_mem {Q : Set (Point n)} {s₁ s₂ : (disjointGraph n).edgeSet} {x y : Point n}
    (h₁ : b s₁ ∈ Q) (h₂ : b s₂ ∈ Q) (hx : x ∈ Q) (hy : y ∈ Q) (h₁₂ : s₁ ≠ s₂) (hx₁ : x ≠ b s₁)
    (hx₂ : x ≠ b s₂) (hy₁ : y ≠ b s₁) (hy₂ : y ≠ b s₂) (hxy : x ≠ y) (hxc : ∀ e, x ≠ c e)
    (hyc : ∀ e, y ≠ c e) {e : Edge n} (he₁ : e ∈ s₁.1) (he₂ : e ∈ s₂.1) (hxe : x ∉ pairSet e)
    (hQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∃ e, x ∈ pairSet e ∧ y ∈ pairSet e) :
    (space n).HasRadonPartition 2 Q := by
  obtain ⟨f₁, hxf₁, hf₁⟩ := hQ x hx _ h₁ hx₁
  obtain ⟨f₂, hxf₂, hf₂⟩ := hQ x hx _ h₂ hx₂
  have hf₁e : e ≠ f₁ := fun h => hxe (h ▸ hxf₁)
  have hf₂e : e ≠ f₂ := fun h => hxe (h ▸ hxf₂)
  have hs₁ : s₁.1 = s(e, f₁) := (Sym2.mem_and_mem_iff hf₁e).1 ⟨he₁, hf₁⟩
  have hs₂ : s₂.1 = s(e, f₂) := (Sym2.mem_and_mem_iff hf₂e).1 ⟨he₂, hf₂⟩
  have hff : f₁ ≠ f₂ := by
    rintro rfl
    exact h₁₂ (Subtype.ext (hs₁.trans hs₂.symm))
  -- The point `y` is in `g_e`, or in both `g_{f₁}` and `g_{f₂}`.
  have hye : y ∈ pairSet e ∨ y ∈ pairSet f₁ ∧ y ∈ pairSet f₂ := by
    obtain ⟨g₁, hyg₁, hg₁⟩ := hQ y hy _ h₁ hy₁
    obtain ⟨g₂, hyg₂, hg₂⟩ := hQ y hy _ h₂ hy₂
    rw [b_mem_pairSet, hs₁, Sym2.mem_iff] at hg₁
    rw [b_mem_pairSet, hs₂, Sym2.mem_iff] at hg₂
    rcases hg₁ with rfl | rfl
    · exact Or.inl hyg₁
    · rcases hg₂ with rfl | rfl
      · exact Or.inl hyg₂
      · exact Or.inr ⟨hyg₁, hyg₂⟩
  replace hye : y ∈ pairSet e := hye.resolve_right fun h =>
    hff (edge_eq_of_mem hxy hxf₁ h.1 hxf₂ h.2)
  rcases y with j | s | g
  · exact radon_of_mem_common hy h₁ h₂ h₁₂ he₁ he₂ hye
  · obtain ⟨f₃, hxf₃, hf₃⟩ := hQ x hx _ hy hxy
    rcases x with i | s' | g
    · -- The point `b s₁` is in the hull of the other three points.
      refine hasRadonPartition_two_of_mem (S := {a i, b s₂, b s}) (T := {b s₁}) (z := b s₁)
        (by simp [Set.insert_subset_iff, hx, h₂, hy]) (by simpa using h₁) ?_ ?_
        ((space n).subset_hull _ rfl)
      · rw [Set.disjoint_singleton_right]
        rintro (h | h | h)
        · exact hx₁ h.symm
        · exact h₁₂ (by injection h)
        · exact hy₁ h.symm
      · refine (mem_hull (by simp)).2 ⟨fun f hf => ?_, fun T _ hT => ?_⟩
        · have h : f = e := edge_eq_of_mem hy₂ (hf (by simp)) (hf (by simp)) hye he₂
          exact absurd (h ▸ hf (Set.mem_insert _ _)) hxe
        · exact b_mem_tripleSet_of_mem hf₁ hxf₁ (hT (Set.mem_insert _ _))
    · -- Here `s'` is the pair of `f₁` and `f₂`, and `f₃` is one of them.
      have hs' : s'.1 = s(f₁, f₂) := (Sym2.mem_and_mem_iff hff).1 ⟨hxf₁, hxf₂⟩
      rw [b_mem_pairSet, hs', Sym2.mem_iff] at hxf₃
      rcases hxf₃ with rfl | rfl
      · exact absurd (edge_eq_of_mem hy₁ hye he₁ hf₃ hf₁) hf₁e
      · exact absurd (edge_eq_of_mem hy₂ hye he₂ hf₃ hf₂) hf₂e
    · exact absurd rfl (hxc g)
  · exact absurd rfl (hyc g)

/-- Every set of four points has a partition into two parts whose hulls have a common point. -/
theorem hasRadonPartition_two (Q : Finset (Point n)) (hQ4 : #Q = 4) :
    (space n).HasRadonPartition 2 (Q : Set (Point n)) := by
  classical
  by_cases hQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∃ e, x ∈ pairSet e ∧ y ∈ pairSet e
  swap
  · push Not at hQ
    obtain ⟨x, hx, y, hy, hxy, h⟩ := hQ
    have h2 : #((Q.erase x).erase y) = 2 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hQ4]
    obtain ⟨u, v, huv, hE⟩ := card_eq_two.1 h2
    have hu : u ∈ (Q.erase x).erase y := hE ▸ mem_insert_self u {v}
    have hv : v ∈ (Q.erase x).erase y := hE ▸ mem_insert_of_mem (mem_singleton_self v)
    simp only [mem_erase] at hu hv
    exact radon_of_no_common hx hy hu.2.2 hv.2.2 (Ne.symm hu.2.1) (Ne.symm hv.2.1)
      (Ne.symm hu.1) (Ne.symm hv.1) huv hxy h
  by_cases hc : ∃ e, c e ∈ Q
  · obtain ⟨e, he⟩ := hc
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1
      (show 1 < #(Q.erase (c e)) by rw [card_erase_of_mem he, hQ4]; omega)
    rw [mem_erase] at hx hy
    have h (z) (hz : z ≠ c e ∧ z ∈ Q) : z ∈ pairSet e := by
      obtain ⟨f, hf, hf'⟩ := hQ z hz.2 _ he hz.1
      rwa [c_mem_pairSet.1 hf'] at hf
    exact hasRadonPartition_two_of_mem (S := {x, y}) (T := {c e}) (z := c e)
      (by simp [Set.insert_subset_iff, hx.2, hy.2]) (by simpa using he)
      (by simp [Ne.symm hx.1, Ne.symm hy.1])
      (c_mem_hull (by simp) fun _ hf => edge_eq_of_mem hxy (hf (by simp)) (hf (by simp))
        (h x hx) (h y hy)) ((space n).subset_hull _ rfl)
  have hc' (x) (hx : x ∈ Q) (e) : x ≠ c e := fun h => hc ⟨e, h ▸ hx⟩
  by_cases hb : ∃ s, b s ∈ Q
  · obtain ⟨s₁, h₁⟩ := hb
    by_cases hb' : ∃ s, s₁ ≠ s ∧ b s ∈ Q
    · -- At least two points of `B`.
      obtain ⟨s₂, h₁₂, h₂⟩ := hb'
      have hbb : b s₁ ≠ b s₂ := fun h => h₁₂ (by injection h)
      obtain ⟨e, he₁, he₂⟩ := hQ _ h₁ _ h₂ hbb
      have h2 : #((Q.erase (b s₁)).erase (b s₂)) = 2 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨hbb.symm, h₂⟩), card_erase_of_mem h₁, hQ4]
      obtain ⟨x, y, hxy, hE⟩ := card_eq_two.1 h2
      have hx : x ∈ (Q.erase (b s₁)).erase (b s₂) := hE ▸ mem_insert_self x {y}
      have hy : y ∈ (Q.erase (b s₁)).erase (b s₂) :=
        hE ▸ mem_insert_of_mem (mem_singleton_self y)
      simp only [mem_erase] at hx hy
      obtain ⟨hx₂, hx₁, hx⟩ := hx
      obtain ⟨hy₂, hy₁, hy⟩ := hy
      by_cases hxe : x ∈ pairSet e
      · by_cases hye : y ∈ pairSet e
        · exact radon_of_common h₁ h₂ hx hy hbb hx₁.symm hy₁.symm hx₂.symm hy₂.symm hxy he₁ he₂
            hxe hye
        · exact radon_of_not_mem h₁ h₂ hy hx h₁₂ hy₁ hy₂ hx₁ hx₂ hxy.symm (hc' y hy) (hc' x hx)
            he₁ he₂ hye hQ
      · exact radon_of_not_mem h₁ h₂ hx hy h₁₂ hx₁ hx₂ hy₁ hy₂ hxy (hc' x hx) (hc' y hy)
          he₁ he₂ hxe hQ
    · -- Exactly one point `b_{e,f}` of `B`: two of the other points are in `e`, or two are in `f`.
      push Not at hb'
      have ha (x) (hx : x ∈ Q.erase (b s₁)) : ∃ i, x = a i := by
        rw [mem_erase] at hx
        rcases x with i | s | g
        · exact ⟨i, rfl⟩
        · exact absurd hx.2 (hb' s fun h => hx.1 (congrArg b h.symm))
        · exact absurd rfl (hc' _ hx.2 g)
      obtain ⟨e, f, hef, rfl⟩ := exists_eq_b s₁
      have : Nonempty (Edge n) := ⟨e⟩
      have : Nonempty (Fin n) := by
        obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #(Q.erase (b ⟨s(e, f), hef⟩)) by
          rw [card_erase_of_mem h₁, hQ4]; omega)
        exact ⟨(ha x hx).choose⟩
      choose! i hi using ha
      have hmaps (x) (hx : x ∈ Q.erase (b ⟨s(e, f), hef⟩)) :
          ∃ g ∈ ({e, f} : Finset (Edge n)), i x ∈ g.1 := by
        obtain ⟨g, hg, hg'⟩ := hQ x (mem_erase.1 hx).2 _ h₁ (mem_erase.1 hx).1
        rw [hi x hx] at hg
        exact ⟨g, by simpa using hg', hg⟩
      choose! g hg hig using hmaps
      obtain ⟨x, hx, y, hy, hxy, hgxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Q.erase (b ⟨s(e, f), hef⟩)) (t := {e, f}) (f := g)
        (by rw [card_erase_of_mem h₁, hQ4]; exact card_le_two.trans_lt (by omega)) hg
      have hij : i x ≠ i y := fun h => hxy (by rw [hi x hx, hi y hy, h])
      refine hasRadonPartition_two_of_mem (S := {x, y}) (T := {b ⟨s(e, f), hef⟩})
        (z := b ⟨s(e, f), hef⟩) ?_ (by simpa using h₁) ?_ ?_ ((space n).subset_hull _ rfl)
      · simp [Set.insert_subset_iff, mem_of_mem_erase hx, mem_of_mem_erase hy]
      · simp [Ne.symm (mem_erase.1 hx).1, Ne.symm (mem_erase.1 hy).1]
      · rw [hi x hx, hi y hy]
        exact b_mem_hull_pair hij (e := g x) (by simpa using hg x hx) (hig x hx)
          (hgxy ▸ hig y hy)
  · -- Four points of `A`.
    have ha (x) (hx : x ∈ Q) : ∃ i, a i = x := by
      rcases x with i | s | g
      · exact ⟨i, rfl⟩
      · exact absurd ⟨s, hx⟩ hb
      · exact absurd rfl (hc' _ hx g)
    obtain ⟨x, y, u, v, hxy, hxu, hxv, hyu, hyv, huv, rfl⟩ := card_eq_four.1 hQ4
    obtain ⟨i, rfl⟩ := ha x (by simp)
    obtain ⟨j, rfl⟩ := ha y (by simp)
    obtain ⟨k, rfl⟩ := ha u (by simp)
    obtain ⟨l, rfl⟩ := ha v (by simp)
    rw [a_injective.ne_iff] at hxy hxu hxv hyu hyv huv
    have hd : Disjoint ({i, j} : Finset (Fin n)) {k, l} := by
      simp [hxu, hxv, hyu, hyv, Ne.symm]
    let e : Edge n := ⟨{i, j}, card_pair hxy⟩
    let f : Edge n := ⟨{k, l}, card_pair huv⟩
    refine hasRadonPartition_two_of_mem (S := {a i, a j}) (T := {a k, a l})
      (z := b ⟨s(e, f), hd⟩) (by simp [Set.insert_subset_iff]) (by simp [Set.insert_subset_iff]) ?_
      (b_mem_hull_pair hxy (e := e) (by simp) (by simp [e]) (by simp [e]))
      (b_mem_hull_pair huv (e := f) (by simp) (by simp [f]) (by simp [f]))
    simp [a_injective.eq_iff, hxu, hxv, hyu, hyv, Ne.symm]

/-- The Radon number of the space is at most `4`. -/
theorem radonNumber_two_le (n : ℕ) : (space n).radonNumber 2 ≤ 4 :=
  ((space n).radonNumber_le_iff_finset_eq (n := 4) one_le_two).2 hasRadonPartition_two

/-- **The Radon number of the space is `4`** (Section 4 of arXiv:2607.29403), for `n ≥ 3`. Three
points of `A` have no partition into two parts whose hulls have a common point. -/
theorem radonNumber_two (hn : 3 ≤ n) : (space n).radonNumber 2 = 4 := by
  classical
  refine (radonNumber_two_le n).antisymm ?_
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 3)
    (by simpa using hn)
  refine (space n).le_radonNumber_of_witness (n := 3) (P := a '' (T : Set (Fin n)))
    (by rw [a_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hT]) fun h => ?_
  obtain ⟨S, S', hU, hd, z, hz, hz'⟩ := ((space n).hasRadonPartition_two_iff _).1 h
  -- One of the two parts has a single element.
  have key {S S' : Set (Point n)} (hU : S ∪ S' = a '' (T : Set (Fin n))) (hd : Disjoint S S')
      {i : Fin n} (hS : S = {a i}) (hz : z ∈ (space n).hull S) (hz' : z ∈ (space n).hull S') :
      False := by
    subst hS
    rw [hull_singleton hn] at hz
    obtain rfl : z = a i := hz
    have hiT : i ∈ T := by
      have h : a i ∈ a '' (T : Set (Fin n)) := hU ▸ Or.inl rfl
      simpa [a_injective.eq_iff] using h
    have h2 : #(T.erase i) = 2 := by rw [card_erase_of_mem hiT, hT]
    have h3 : a i ∈ pairSet ⟨T.erase i, h2⟩ := by
      refine hull_subset_pairSet (fun x hx => ?_) hz'
      obtain ⟨j, hj, rfl⟩ : x ∈ a '' (T : Set (Fin n)) := hU ▸ Or.inr hx
      refine mem_erase.2 ⟨fun hji => ?_, hj⟩
      exact Set.disjoint_left.1 hd rfl (hji ▸ hx)
    simp at h3
  have hcard : S.encard + S'.encard = 3 := by
    rw [← Set.encard_union_eq hd, hU, a_injective.encard_image, Set.encard_coe_eq_coe_finsetCard,
      hT]
    rfl
  have hne {S : Set (Point n)} (hz : z ∈ (space n).hull S) : S.encard ≠ 0 := by
    rw [Set.encard_ne_zero]
    by_contra h0
    simp [Set.not_nonempty_iff_eq_empty.1 h0] at hz
  have hone : S.encard = 1 ∨ S'.encard = 1 := by
    have h1 := hne hz
    have h2 := hne hz'
    generalize S.encard = p at *
    generalize S'.encard = q at *
    cases p <;> cases q <;> first | (norm_cast at *; omega) | simp at hcard
  rcases hone with h1 | h1
  · obtain ⟨x, hx⟩ := Set.encard_eq_one.1 h1
    obtain ⟨i, -, rfl⟩ : x ∈ a '' (T : Set (Fin n)) := hU ▸ Or.inl (hx ▸ rfl)
    exact key hU hd hx hz hz'
  · obtain ⟨x, hx⟩ := Set.encard_eq_one.1 h1
    obtain ⟨i, -, rfl⟩ : x ∈ a '' (T : Set (Fin n)) := hU ▸ Or.inr (hx ▸ rfl)
    exact key ((Set.union_comm _ _).trans hU) hd.symm hx hz' hz

end PairTriple

/-- **A convexity space with Radon number `4` and `r_t ≥ 3 t - 1` on `O(t⁴)` points** (Section 4 of
arXiv:2607.29403, a simplification of a construction of B. Bukh). For each `t ≥ 3` there is a
convexity space with at most `11 t⁴` points and Radon number `r_2 = 4` in which some set of
`3 t - 2` points has no partition into `t` parts whose hulls have a common point. The partition
conjecture of J. Eckhoff asked for `r_t ≤ (t - 1) (r_2 - 1) + 1`, which is `3 t - 2` for
`r_2 = 4`. -/
theorem exists_radonNumber_eq_four {t : ℕ} (ht : 3 ≤ t) :
    ∃ (X : Type) (_ : Fintype X) (C : Convex.ConvexStructure X),
      Fintype.card X ≤ 11 * t ^ 4 ∧ C.radonNumber 2 = 4 ∧
        ((3 * t - 1 : ℕ) : ℕ∞) ≤ C.radonNumber t ∧
        ((3 * t - 1 : ℕ) : ℕ∞) ≤ partitionNumber C.toClosureSpace t :=
  ⟨PairTriple.Point (3 * t - 2), inferInstance, toConvexStructure (PairTriple.space (3 * t - 2)),
    PairTriple.card_point_le t, PairTriple.radonNumber_two (by omega), PairTriple.le_radonNumber ht,
    (PairTriple.le_radonNumber ht).trans (radonNumber_le_partitionNumber (by omega))⟩

end TopComb.AbstractConvexity
