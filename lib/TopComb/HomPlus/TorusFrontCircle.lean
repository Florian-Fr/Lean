module

public import TopComb.HomPlus.TorusFrontThin
public import TopComb.Nerve.Circular.HomotopyType
public import TauCeti.Geometry.Sphere.Circle

/-!
# The homotopy type of the complex of torus fronts

Let `m, n ≥ 1` and `m + n > m g`. The complex of the thin flips collapses onto a cycle, and so does
the complex of torus fronts.

* `garlandSet`: the cubes of the garland and their end vertices. The chains in this set form a cycle
  with `2 (m + n) / gcd(m, n)` vertices (`map_nervePre_eq_fullSub_garlandSet`); each cube
  contributes a path between its two end vertices.
* `collapsesTo_garlandSet`, `frontComplex_collapsesTo_garlandSet`: the collapses of the barycentric
  subdivisions onto this cycle.
* `nonempty_homotopyEquiv_thinComplex`, `nonempty_homotopyEquiv_frontComplex`: both complexes are
  homotopy equivalent to the circle.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: the remark after
  Proposition 20.20, p. 366.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.TorusFront

variable {m n g : ℕ} [NeZero (m + n)] {hm : 0 < m} {hn : 0 < n}

/-! ### The cycle of the cubes and their end vertices -/

/-- The end vertices and the cubes of the garland in cyclic order: `v 0, Q 0, v 1, Q 1, …`. -/
noncomputable def garlandCell (hm : 0 < m) (hn : 0 < n) (j : ℤ) : Flip m n :=
  if j % 2 = 0 then thinVertex hm hn (j / 2) else thinCube hm hn (j / 2)

theorem garlandCell_even (k : ℤ) : garlandCell hm hn (2 * k) = thinVertex hm hn k := by
  rw [garlandCell, ite_eq_left (by omega), show 2 * k / 2 = k by omega]

theorem garlandCell_odd (k : ℤ) : garlandCell hm hn (2 * k + 1) = thinCube hm hn k := by
  rw [garlandCell, ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

theorem garlandCell_eq_iff (i j : ℤ) : garlandCell hm hn i = garlandCell hm hn j ↔
    (i : ZMod (2 * ((m + n) / m.gcd n))) = j := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' i <;> obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' j
  · rw [garlandCell_even, garlandCell_even, thinVertex_eq_iff, ZMod.intCast_eq_intCast_iff_dvd_sub,
      ← mul_sub, Nat.cast_mul]
    exact (mul_dvd_mul_iff_left two_ne_zero).symm
  · rw [garlandCell_even, garlandCell_odd]
    refine iff_of_false (Ne.symm thinCube_ne_thinVertex) fun ⟨c, hc⟩ => ?_
    rw [Nat.cast_mul, Nat.cast_two, mul_assoc] at hc
    omega
  · rw [garlandCell_even, garlandCell_odd]
    refine iff_of_false thinCube_ne_thinVertex fun ⟨c, hc⟩ => ?_
    rw [Nat.cast_mul, Nat.cast_two, mul_assoc] at hc
    omega
  · rw [garlandCell_odd, garlandCell_odd, thinCube_eq_iff, ZMod.intCast_eq_intCast_iff_dvd_sub,
      show 2 * l + 1 - (2 * k + 1) = 2 * (l - k) by ring, Nat.cast_mul]
    exact (mul_dvd_mul_iff_left two_ne_zero).symm

/-- Neighbours in the cyclic order are comparable. -/
theorem garlandCell_comparable (j : ℤ) : garlandCell hm hn j ≤ garlandCell hm hn (j + 1) ∨
    garlandCell hm hn (j + 1) ≤ garlandCell hm hn j := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' j
  · rw [garlandCell_even, garlandCell_odd]
    exact Or.inl (thinVertex_le_thinCube k)
  · rw [garlandCell_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, garlandCell_even]
    exact Or.inr (thinVertex_succ_le_thinCube k)

theorem le_thinVertex_iff {F : Flip m n} {l : ℤ} :
    F ≤ thinVertex hm hn l ↔ F = thinVertex hm hn l := by
  refine ⟨fun h => ?_, fun h => h.le⟩
  have h₁ : F.north ∈ ({(thinVertex hm hn l).north} : Finset _) := by
    rw [← members_vertex (thinVertex hm hn l).card_north, ← thinVertex_eq_vertex]
    exact Flip.members_subset h F.north_mem_members
  have h₂ := h.1
  rw [thinVertex_corners, subset_empty] at h₂
  exact Flip.ext (mem_singleton.1 h₁) (by rw [h₂, thinVertex_corners])

/-- The set of the cubes of the garland and of their end vertices. -/
noncomputable def garlandSet (hm : 0 < m) (hn : 0 < n) : Set (Flip m n) :=
  Set.range (garlandCell hm hn)

theorem mem_garlandSet {F : Flip m n} : F ∈ garlandSet hm hn ↔
    (∃ k, F = thinVertex hm hn k) ∨ ∃ k, F = thinCube hm hn k := by
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' j
    exacts [Or.inl ⟨k, garlandCell_even k⟩, Or.inr ⟨k, garlandCell_odd k⟩]
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [⟨_, garlandCell_even k⟩, ⟨_, garlandCell_odd k⟩]

/-- A chain of cubes and end vertices is contained in a pair of neighbours. -/
theorem exists_subset_pair {s : Finset (Flip m n)} (hne : s.Nonempty)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) (hsub : (s : Set (Flip m n)) ⊆ garlandSet hm hn) :
    ∃ j, s ⊆ {garlandCell hm hn j, garlandCell hm hn (j + 1)} := by
  have hvv : ∀ k l, thinVertex hm hn k ∈ s → thinVertex hm hn l ∈ s →
      thinVertex hm hn k = thinVertex hm hn l := fun k l hk hl =>
    (hs _ hk _ hl).elim le_thinVertex_iff.1 fun h => (le_thinVertex_iff.1 h).symm
  by_cases hQ : ∃ k, thinCube hm hn k ∈ s
  · obtain ⟨k, hk⟩ := hQ
    have key : ∀ x ∈ s, x = thinCube hm hn k ∨ x = thinVertex hm hn k ∨
        x = thinVertex hm hn (k + 1) := by
      intro x hx
      rcases mem_garlandSet.1 (hsub hx) with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · rcases hs _ hx _ hk with h | h
        · exact Or.inr (thinVertex_le_thinCube_iff.1 h)
        · exact (thinCube_ne_thinVertex (le_thinVertex_iff.1 h)).elim
      · rcases hs _ hx _ hk with h | h
        · exact Or.inl (thinCube_le_iff.1 h)
        · exact Or.inl (thinCube_le_iff.1 h).symm
    by_cases hv : thinVertex hm hn k ∈ s
    · refine ⟨2 * k, fun x hx => ?_⟩
      rw [garlandCell_even, garlandCell_odd, mem_insert, mem_singleton]
      rcases key x hx with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inl (h ▸ hvv _ _ (h ▸ hx) hv)
    · refine ⟨2 * k + 1, fun x hx => ?_⟩
      rw [garlandCell_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, garlandCell_even, mem_insert,
        mem_singleton]
      rcases key x hx with h | h | h
      · exact Or.inl h
      · exact (hv (h ▸ hx)).elim
      · exact Or.inr h
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := mem_garlandSet.1 (hsub hx)
    · refine ⟨2 * l, fun y hy => ?_⟩
      rw [garlandCell_even, mem_insert]
      obtain ⟨l', rfl⟩ | ⟨l', rfl⟩ := mem_garlandSet.1 (hsub hy)
      · exact Or.inl (hvv _ _ hy hx)
      · exact (hQ ⟨l', hy⟩).elim
    · exact (hQ ⟨l, hx⟩).elim

instance : NeZero (2 * ((m + n) / m.gcd n)) := ⟨by
  have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_neZero (m + n)) (dvd_add (Nat.gcd_dvd_left m n)
    (Nat.gcd_dvd_right m n))) (by exact_mod_cast gcd_pos_int (m := m) (n := n))
  omega⟩

open Fin.NatCast in
theorem intCast_val_add {L : ℕ} [NeZero L] (i : Fin L) (t : ℕ) :
    (((i + (t : Fin L)).val : ℤ) : ZMod L) = ((i.val + t : ℤ) : ZMod L) := by
  rw [Fin.val_add, Fin.val_natCast, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_mod]
  push_cast
  rfl

open Fin.NatCast in
theorem garlandCell_val_add (i : Fin (2 * ((m + n) / m.gcd n))) (t : ℕ) :
    garlandCell hm hn ((i + (t : Fin (2 * ((m + n) / m.gcd n)))).val : ℤ) =
      garlandCell hm hn (i.val + t) := by
  rw [garlandCell_eq_iff, intCast_val_add]

/-- **The chains of cubes and end vertices form a cycle** with `2 (m + n) / gcd(m, n)` vertices. -/
theorem map_nervePre_eq_fullSub_garlandSet :
    (Circular.nervePre (2 * ((m + n) / m.gcd n)) 1).map
      (fun i : Fin (2 * ((m + n) / m.gcd n)) => garlandCell hm hn i.val) =
        fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex (garlandSet hm hn) := by
  classical
  refine SetLike.ext fun s => ?_
  rw [mem_map_iff, Circular.nervePre_eq, mem_fullSub]
  constructor
  · rintro ⟨t, ⟨hne, _, ⟨i, rfl⟩, ht⟩, rfl⟩
    refine ⟨mem_orderComplex_iff'.2 ⟨hne.image _, ?_⟩, ?_⟩
    · have key : ∀ x ∈ t, garlandCell hm hn x.val = garlandCell hm hn i.val ∨
          garlandCell hm hn x.val = garlandCell hm hn (i.val + 1) := fun x hx => by
        obtain ⟨u, hu, rfl⟩ := mem_image.1 (ht hx)
        rw [garlandCell_val_add]
        obtain rfl | rfl : u = 0 ∨ u = 1 := by
          have := mem_range.1 hu
          omega
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
      simp only [forall_mem_image]
      intro x hx y hy
      have h := garlandCell_comparable (hm := hm) (hn := hn) i.val
      rcases key x hx with h₁ | h₁ <;> rcases key y hy with h₂ | h₂ <;> rw [h₁, h₂]
      exacts [Or.inl le_rfl, h, h.symm, Or.inl le_rfl]
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      exact ⟨_, rfl⟩
  · rintro ⟨hs, hsub⟩
    obtain ⟨hne, hs⟩ := mem_orderComplex_iff'.1 hs
    obtain ⟨j, hj⟩ := exists_subset_pair hne hs hsub
    let i : Fin (2 * ((m + n) / m.gcd n)) :=
      ⟨(j : ZMod (2 * ((m + n) / m.gcd n))).val, ZMod.val_lt _⟩
    have hi : ∀ t : ℕ, garlandCell hm hn (i.val + t) = garlandCell hm hn (j + t) := fun t => by
      rw [garlandCell_eq_iff, Int.cast_add, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    have himage : ((Circular.cyclicInterval _ i 1).filter
        fun x => garlandCell hm hn x.val ∈ s).image (fun x => garlandCell hm hn x.val) = s := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        exact (mem_filter.1 hy).2
      · intro hx
        obtain ⟨t, ht, rfl⟩ : ∃ t ∈ range 2, x = garlandCell hm hn (i.val + (t : ℕ)) := by
          have := hj hx
          rw [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact ⟨0, by simp, by rw [hi]; simp⟩
          · exact ⟨1, by simp, by rw [hi]; simp⟩
        rw [← garlandCell_val_add] at hx ⊢
        exact mem_image_of_mem (fun x : Fin _ => garlandCell hm hn x.val)
          (mem_filter.2 ⟨mem_image_of_mem _ ht, hx⟩)
    refine ⟨_, ⟨?_, _, ⟨i, rfl⟩, filter_subset _ _⟩, himage⟩
    exact image_nonempty.1 (himage.symm ▸ hne)

/-! ### The collapse of the garland onto the cycle -/

theorem thinCube_eq_of_le {F : Flip m n} {k l : ℤ} (hF : ∀ j, F ≠ thinVertex hm hn j)
    (hk : F ≤ thinCube hm hn k) (hl : F ≤ thinCube hm hn l) :
    thinCube hm hn k = thinCube hm hn l := by
  by_contra hne
  rcases eq_thinVertex_of_le_of_le hk hl hne with h | h
  exacts [hF _ h.1, hF _ h.1]

/-- **The complex of the thin flips collapses onto a cycle.** The barycentric subdivision of the
garland collapses to the cycle formed by the cubes and their end vertices. -/
theorem collapsesTo_garlandSet (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    CollapsesTo (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex
      (thinComplex m n g))
      (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex (garlandSet hm hn)) := by
  classical
  have hmem := fun F => mem_thinComplex_iff (F := F) hm hn hg
  let φ : Flip m n → Flip m n := fun F =>
    if h : (∀ j, F ≠ thinVertex hm hn j) ∧ ∃ k, F ≤ thinCube hm hn k then
      thinCube hm hn h.2.choose else F
  have h₁ : ∀ j, φ (thinVertex hm hn j) = thinVertex hm hn j := fun j =>
    dite_eq_right fun h => h.1 j rfl
  have h₂ : ∀ {F k}, (∀ j, F ≠ thinVertex hm hn j) → F ≤ thinCube hm hn k →
      φ F = thinCube hm hn k := fun {F k} hF hk => by
    have h : (∀ j, F ≠ thinVertex hm hn j) ∧ ∃ k, F ≤ thinCube hm hn k := ⟨hF, k, hk⟩
    rw [show φ F = thinCube hm hn h.2.choose from dite_eq_left h]
    exact thinCube_eq_of_le hF h.2.choose_spec hk
  have h₃ : ∀ F ∈ thinComplex m n g, F ≤ φ F := fun F hF => by
    by_cases h : ∀ j, F ≠ thinVertex hm hn j
    · obtain ⟨k, hk⟩ := (hmem F).1 hF
      rwa [h₂ h hk]
    · push Not at h
      obtain ⟨j, rfl⟩ := h
      rw [h₁]
  refine collapsesTo_fullSub_of_ascending (Set.toFinite _) ?_ φ ?_ ?_ ?_ h₃
  · intro F hF
    rcases mem_garlandSet.1 hF with ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [(hmem _).2 ⟨k, thinVertex_le_thinCube k⟩, (hmem _).2 ⟨k, le_rfl⟩]
  · intro F _ G hG hFG
    by_cases h : ∀ j, F ≠ thinVertex hm hn j
    · have h' : ∀ j, G ≠ thinVertex hm hn j := by
        rintro j rfl
        exact h j (le_thinVertex_iff.1 hFG)
      obtain ⟨k, hk⟩ := (hmem G).1 hG
      rw [h₂ h (hFG.trans hk), h₂ h' hk]
    · push Not at h
      obtain ⟨j, rfl⟩ := h
      rw [h₁]
      exact hFG.trans (h₃ G hG)
  · intro F hF
    refine mem_garlandSet.2 ?_
    by_cases h : ∀ j, F ≠ thinVertex hm hn j
    · obtain ⟨k, hk⟩ := (hmem F).1 hF
      exact Or.inr ⟨k, h₂ h hk⟩
    · push Not at h
      obtain ⟨j, rfl⟩ := h
      exact Or.inl ⟨j, h₁ j⟩
  · intro F hF
    rcases mem_garlandSet.1 hF with ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [h₁ k, h₂ (fun _ => thinCube_ne_thinVertex) le_rfl]

/-- The cycle of the cubes and their end vertices is homotopy equivalent to the circle. -/
theorem nonempty_homotopyEquiv_garlandSet (hm : 0 < m) (hn : 0 < n) :
    Nonempty (Poly (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex
      (garlandSet hm hn)) ≃ₕ Circle) := by
  classical
  have hK := two_le_div hm hn
  rw [← map_nervePre_eq_fullSub_garlandSet]
  obtain ⟨e₁⟩ := nonempty_homeomorph_map
    (K := Circular.nervePre (2 * ((m + n) / m.gcd n)) 1)
    (f := fun i : Fin (2 * ((m + n) / m.gcd n)) => garlandCell hm hn i.val) (by
      intro i _ j _ h
      rw [garlandCell_eq_iff, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h
      exact Fin.ext h)
  obtain ⟨e₂⟩ := Circular.nonempty_homotopyEquiv_nerveComplex_odd
    (n := 2 * ((m + n) / m.gcd n)) (k := 1) 0 (by omega) (by omega)
  exact ⟨(e₁.symm.toHomotopyEquiv.trans
    ((realizationHomeomorph _).symm.toHomotopyEquiv.trans e₂)).trans
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv⟩

/-- For `n > m (g - 1)` the complex of the thin flips is homotopy equivalent to the circle. -/
theorem nonempty_homotopyEquiv_thinComplex (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    Nonempty (Poly (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex
      (thinComplex m n g)) ≃ₕ Circle) := by
  classical
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_of_collapsesTo (collapsesTo_garlandSet hm hn hg)
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_garlandSet hm hn
  exact ⟨e₁.trans e₂⟩

/-- **The complex of torus fronts collapses onto a cycle**: for `n > m (g - 1)` its barycentric
subdivision collapses to the cycle formed by the cubes of the garland and their end vertices. -/
theorem frontComplex_collapsesTo_garlandSet (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    CollapsesTo (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex
      (frontComplex m n g))
      (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex (garlandSet hm hn)) :=
  (collapsesTo_thinComplex hm hn g).trans (collapsesTo_garlandSet hm hn hg)

/-- For `n > m (g - 1)` the complex of torus fronts is homotopy equivalent to the circle. -/
theorem nonempty_homotopyEquiv_frontComplex (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    Nonempty (Poly (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex
      (frontComplex m n g)) ≃ₕ Circle) := by
  classical
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_of_collapsesTo (collapsesTo_thinComplex hm hn g)
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_thinComplex hm hn hg
  exact ⟨e₁.trans e₂⟩

end TopComb.TorusFront
