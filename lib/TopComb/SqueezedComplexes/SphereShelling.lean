module

public import TopComb.Shelling.RestrictionFaces
public import TopComb.SqueezedComplexes.SphereRestriction

/-!
# Shellings of squeezed spheres

Let `D` be an initial set of tuples and let `tot` be a total order of `D` that extends the order of
the entries.

* `TopComb.Squeezed.IsInitialSet.not_sphereFace_subset_of_ridgeLT`: the restriction face of a facet
  of the squeezed sphere is not contained in an earlier facet.
* `TopComb.Squeezed.IsInitialSet.isShellingOrder_ridge`: **the order `ridgeLT tot` of the facets of
  the squeezed sphere is a shelling order**, and `sphereFace x` is the restriction face of `x`.
* `TopComb.Squeezed.IsInitialSet.isShellable_boundary`: squeezed spheres are shellable.

## References

* C. W. Lee, *Kalai's squeezed spheres are shellable*, Discrete Comput. Geom. 24 (2000), 391–396.
* L. E. Grisales Gómez, *Shellability of relative squeezed balls and spheres*, arXiv:2607.20717,
  Theorem 3.5.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.Squeezed

variable {t : ℕ} {a b : Fin t → ℕ} {i : Fin t} {D : Finset (Fin t → ℕ)}
  {tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop}

/-- A ridge `facet b ∖ {b j + 1}` before `facet a ∖ {a i + 1}` does not contain the restriction
face. -/
private theorem not_subset_true (hD : IsInitialSet D) (htot : IsLinearExtension D tot) (ha : a ∈ D)
    {j : Fin t} (hi : a i = 2 * i + 1) (hb : b ∈ D)
    (h : tot b a ∨ b = a ∧ i < j) : ¬ sphereFace (a, i, true) ⊆ ridge (b, j, true) := by
  intro hX
  have hadm := hD.isAdmissible a ha
  have hbadm := hD.isAdmissible b hb
  have hmem : ∀ p, i < p → a p + 1 ∈ ridge (b, j, true) := fun p hp =>
    hX (mem_sphereFace_true.2 ⟨p, hp, rfl⟩)
  rcases h with h | ⟨rfl, hij⟩
  · have hle : a ≤ b := fun p => by
      rcases le_or_gt p i with hp | hp
      · rw [hadm.eq_of_le hp hi]
        exact hbadm.two_mul_lt p
      · exact Nat.succ_le_succ_iff.1 (le_add_one_of_forall_mem_facet (x := fun p => a p + 1)
          hbadm.isSpaced p (fun q r _ hqr => Nat.add_lt_add_right (hadm.isSpaced q r hqr) 1)
          fun q hq => ridge_subset _ (hmem q (hp.trans_le hq)))
    rcases hle.eq_or_lt with rfl | hlt
    · exact htot.irrefl _ ha h
    · exact htot.asymm hb ha h (htot.of_lt _ ha _ hb hlt)
  · exact notMem_erase _ _ (hmem j hij)

/-- A ridge before `facet a ∖ {a i}` does not contain the restriction face. -/
private theorem not_subset_false (hD : IsInitialSet D) (ha : a ∈ D) (hR : pushRight a i ∉ D)
    {y : (Fin t → ℕ) × Fin t × Bool} (hy : y ∈ boundaryRidges D)
    (h : ridgeLT tot y (a, i, false)) : ¬ sphereFace (a, i, false) ⊆ ridge y := by
  intro hX
  obtain ⟨b, j, s⟩ := y
  have hb : b ∈ D := (mem_boundaryRidges.1 hy).1
  have hadm := hD.isAdmissible a ha
  have hbadm := hD.isAdmissible b hb
  have hs := hadm.isSpaced
  have hsb := hbadm.isSpaced
  have hX1 : ∀ p, p ≤ i ∨ InRun a i p → a p + 1 ∈ ridge (b, j, s) := fun p hp =>
    hX (mem_sphereFace_false.2 (.inl ⟨p, hp, rfl⟩))
  have hX2 : ∀ p, i < p → a p ∈ ridge (b, j, s) := fun p hp =>
    hX (mem_sphereFace_false.2 (.inr ⟨p, hp, rfl⟩))
  -- one element of the restriction face in every pair
  let x : Fin t → ℕ := fun p => if p ≤ i ∨ InRun a i p then a p + 1 else a p
  have hx1 : ∀ p, p ≤ i ∨ InRun a i p → x p = a p + 1 := fun p hp => ite_eq_left hp
  have hx2 : ∀ p, ¬ (p ≤ i ∨ InRun a i p) → x p = a p := fun p hp => ite_eq_right hp
  have hxm : ∀ p, x p ∈ ridge (b, j, s) := fun p => by
    by_cases hp : p ≤ i ∨ InRun a i p
    · rw [hx1 p hp]
      exact hX1 p hp
    · rw [hx2 p hp]
      exact hX2 p (not_le.1 fun h => hp (.inl h))
  have hxs : IsSpaced x := fun p q hpq => by
    have h1 := hs p q hpq
    by_cases hq : q ≤ i ∨ InRun a i q
    · rw [hx1 q hq]
      have : x p ≤ a p + 1 := by
        simp only [x]
        split_ifs <;> omega
      omega
    · rw [hx2 q hq]
      by_cases hp : p ≤ i ∨ InRun a i p
      · rw [hx1 p hp]
        have hiq : i < q := not_le.1 fun h => hq (.inl h)
        have h2 := hs.add_le hiq.le
        have h3 : a q ≠ a i + 2 * (q - i : ℕ) := fun e => hq (.inr ⟨hiq.le, e⟩)
        have h4 := Fin.lt_def.1 hpq
        have h5 := Fin.lt_def.1 hiq
        have h6 := hs.add_le hpq.le
        rcases hp with hp | hp
        · have h7 := hs.add_le hp
          have h8 := Fin.le_def.1 hp
          omega
        · have h7 := hp.2
          have h8 := Fin.le_def.1 hp.1
          omega
      · rw [hx2 p hp]
        exact h1
  have hxb := le_and_le_of_forall_mem_facet hxs hsb fun p => ridge_subset _ (hxm p)
  have hxj := hxb j
  cases s with
  | true =>
    have hj := (hD.mem_boundaryRidges_true.1 hy).2
    have h1 : x j ≠ b j + 1 := (mem_erase.1 (hxm j)).1
    have h2 := hadm.two_mul_lt j
    by_cases hp : j ≤ i ∨ InRun a i j
    · rw [hx1 j hp] at h1 hxj
      omega
    · rw [hx2 j hp] at h1 hxj
      have hij : i < j := not_le.1 fun h => hp (.inl h)
      have h3 := hadm.two_mul_lt i
      have h4 := hs.add_le hij.le
      have h5 := Fin.lt_def.1 hij
      exact hp (.inr ⟨hij.le, by omega⟩)
  | false =>
    have h1 : x j ≠ b j := (mem_erase.1 (hxm j)).1
    have hA : i < j → b j ≠ a j := fun hij e => by
      have h2 := (mem_erase.1 (hX2 j hij)).1
      exact h2 e.symm
    rcases (ridgeLT_false_false rfl rfl).1 h with ⟨h2, h3, p, h4, h5⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ |
      ⟨h2, h3, p, h4, h5⟩
    · simp only at h2 h3 h4
      subst h2
      have hp : p < i := not_le.1 fun hp => h4.ne (h3 p hp)
      have h6 := hxb p
      rw [hx1 p (.inl hp.le)] at h6
      omega
    · exact hA h2 (h3 j h2.le)
    · exact hA (not_le.1 fun hle => h3 (h2.mono hle)) (h2 j le_rfl)
    · simp only at h2 h4 h5
      have hip : i ≤ p := not_lt.1 fun hp => h2 fun q hq => (h5 q (hp.trans_le hq)).symm
      have hrp : InRun a i p := by
        by_contra hr
        have h6 := hxb p
        by_cases hpi : p ≤ i
        · obtain rfl := hpi.antisymm hip
          exact hr ⟨le_rfl, by simp⟩
        · rw [hx2 p fun h => h.elim hpi hr] at h6
          omega
      have hrun : ∀ q, i ≤ q → q ≤ p → InRun a i q := fun q h7 h8 => ⟨h7, by
        have := hs.add_le h7
        have := hs.add_le h8
        have := Fin.le_def.1 h7
        have := Fin.le_def.1 h8
        have := hrp.2
        omega⟩
      -- the pairs of the run are moved by one
      have hup : ∀ n : ℕ, ∀ q : Fin t, i ≤ q → (q : ℕ) + n = p → b q = a q + 1 := by
        intro n
        induction n with
        | zero =>
          intro q _ hqp
          obtain rfl : q = p := Fin.ext hqp
          have h6 := hxb q
          rw [hx1 q (.inr hrp)] at h6
          omega
        | succ n ih =>
          intro q hiq hqp
          have hp' := p.2
          have hqr : q < ⟨q + 1, by omega⟩ := Fin.lt_def.2 (by simp only; omega)
          have h7 := ih ⟨q + 1, by omega⟩ (hiq.trans hqr.le) (by simp only; omega)
          have h8 := (hrun q hiq (Fin.le_def.2 (by omega))).2
          have h9 := (hrun ⟨q + 1, by omega⟩ (hiq.trans hqr.le)
            (Fin.le_def.2 (by simp only; omega))).2
          have h10 := hxb q
          rw [hx1 q (.inr (hrun q hiq (Fin.le_def.2 (by omega))))] at h10
          by_contra hne
          obtain ⟨r, hr⟩ := mem_facet.1 (ridge_subset _ (hX2 _ (hiq.trans_lt hqr)))
          have hiq' := Fin.le_def.1 hiq
          simp only at h7 h9 hr
          rcases lt_or_ge q r with hqr' | hqr'
          · have h11 := hsb.strictMono.monotone (show (⟨q + 1, by omega⟩ : Fin t) ≤ r from
              Fin.le_def.2 (by have := Fin.lt_def.1 hqr'; simp only; omega))
            omega
          · have h11 := hsb.strictMono.monotone hqr'
            omega
      refine hR (hD.mem_of_le b hb _ (hadm.pushRight i) fun q => ?_)
      change pushRight a i q ≤ b q
      rcases lt_or_ge q i with hq | hq
      · rw [pushRight_of_lt a hq]
        have h6 := hxb q
        rw [hx1 q (.inl hq.le)] at h6
        omega
      · rcases le_or_gt q p with hqp | hqp
        · rw [hup (p - q) q hq (by have := Fin.le_def.1 hqp; omega)]
          exact pushRight_le a i q
        · rw [← h5 q hqp]
          refine (ite_eq_right fun hr => ?_).le
          have h6 := hup 0 p hip rfl
          have h7 := hsb.add_le hqp.le
          have h8 := h5 q hqp
          have h9 := hrp.2
          have h10 := Fin.lt_def.1 hqp
          have h11 := Fin.le_def.1 hip
          have h12 := hr.2
          omega

/-- **The second condition for a restriction face.** The set `sphereFace x` is not contained in a
ridge that comes before `x`. -/
theorem IsInitialSet.not_sphereFace_subset_of_ridgeLT (hD : IsInitialSet D)
    (htot : IsLinearExtension D tot) {x y : (Fin t → ℕ) × Fin t × Bool} (hx : x ∈ boundaryRidges D)
    (hy : y ∈ boundaryRidges D) (h : ridgeLT tot y x) : ¬ sphereFace x ⊆ ridge y := by
  obtain ⟨a, i, s⟩ := x
  have ha : a ∈ D := (mem_boundaryRidges.1 hx).1
  cases s with
  | true =>
    have hi := (hD.mem_boundaryRidges_true.1 hx).2
    obtain ⟨b, j, u⟩ := y
    cases u with
    | true =>
      exact not_subset_true hD htot ha hi (mem_boundaryRidges.1 hy).1
        ((ridgeLT_true_true rfl rfl).1 h)
    | false => exact absurd h (not_ridgeLT_false_true rfl rfl)
  | false => exact not_subset_false hD ha (mem_boundaryRidges_false.1 hx).2 hy h

/-- **The order of the facets of a squeezed sphere is a shelling order.** The restriction face of
the ridge `x` is `sphereFace x`. -/
theorem IsInitialSet.isShellingOrder_ridge (hD : IsInitialSet D) (htot : IsLinearExtension D tot)
    {m : ℕ} {e : Fin m → (Fin t → ℕ) × Fin t × Bool}
    (he : Set.range e = (boundaryRidges D : Set _)) (hlt : ∀ j k, j < k → ridgeLT tot (e j) (e k)) :
    IsShellingOrder (2 * t - 2) (fun j => ridge (e j)) ∧
      ∀ j, restrictionSet (fun j => ridge (e j)) j = sphereFace (e j) := by
  have hadm : ∀ x ∈ boundaryRidges D, IsSpaced x.1 := fun x hx =>
    (hD.isAdmissible _ (mem_boundaryRidges.1 hx).1).isSpaced
  refine Shelling.isShellingOrder_of_relation (S := (boundaryRidges D : Set _)) (f := ridge)
    (X := sphereFace) (r := ridgeLT tot) (fun x hx => ?_)
    (fun x hx => sphereFace_subset_ridge (hadm x (mem_coe.1 hx)) x.2)
    (fun x hx v hv => hD.exists_ridgeLT_of_mem_sphereFace htot (mem_coe.1 hx) hv)
    (fun x hx y hy h => hD.not_sphereFace_subset_of_ridgeLT htot (mem_coe.1 hx) (mem_coe.1 hy) h)
    (fun x hx y hy h h' => ?_) he hlt
  · have := pos_of_ridge x
    rw [card_ridge (hadm x (mem_coe.1 hx))]
    omega
  · have h1 := isStrictTotalOrder_ridgeLT htot
    exact h1.irrefl ⟨x, hx⟩ (h1.trans ⟨x, hx⟩ ⟨y, hy⟩ ⟨x, hx⟩ h h')

/-- The facets of a squeezed sphere have an enumeration in the order `ridgeLT tot`. -/
theorem IsInitialSet.exists_ridge_enumeration (htot : IsLinearExtension D tot) :
    ∃ e : Fin (boundaryRidges D).card → (Fin t → ℕ) × Fin t × Bool,
      Set.range e = (boundaryRidges D : Set _) ∧ ∀ j k, j < k → ridgeLT tot (e j) (e k) :=
  Shelling.exists_enumeration _ _ (isStrictTotalOrder_ridgeLT htot)

/-- The sequence of the ridges generates the squeezed sphere. -/
theorem IsInitialSet.boundary_eq_ofFacets (hD : IsInitialSet D) (ht : 1 ≤ t) {m : ℕ}
    {e : Fin m → (Fin t → ℕ) × Fin t × Bool}
    (he : Set.range e = (boundaryRidges D : Set _)) :
    (ofFacetFinset (D.image facet)).pseudomanifoldBoundary (2 * t - 1) =
      ofFacets fun j => ridge (e j) := by
  rw [pseudomanifoldBoundary_complex hD.isAdmissible ht]
  refine Shelling.ofFacetFinset_eq_ofFacets ?_
  rw [coe_image, ← he, ← Set.range_comp]
  rfl

/-- **Squeezed spheres are shellable.** -/
theorem IsInitialSet.isShellable_boundary (hD : IsInitialSet D) (ht : 1 ≤ t) :
    ((ofFacetFinset (D.image facet)).pseudomanifoldBoundary (2 * t - 1)).IsShellable
      (2 * t - 2) := by
  obtain ⟨e, he, hlt⟩ := IsInitialSet.exists_ridge_enumeration (isLinearExtension_revLex D)
  exact isShellable_iff.2 ⟨_, _, (hD.isShellingOrder_ridge (isLinearExtension_revLex D) he hlt).1,
    hD.boundary_eq_ofFacets ht he⟩

end TopComb.Squeezed
