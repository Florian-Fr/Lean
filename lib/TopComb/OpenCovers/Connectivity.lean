module

public import TopComb.Connectivity.Skeleton
public import TopComb.Nerve.PartitionNerve
public import TopComb.OpenCovers.Lifting

/-!
# The connectivity version of the nerve theorem for open covers

Let a paracompact Hausdorff space `X` be the union of a family of nonempty open sets `A i`, finite
or infinite, such that every nonempty intersection of `t` of them is `(d - t)`-connected. Then the
map from `X` to the realization of the nerve that is given by a partition of unity is `d`-connected
(`TopComb.OpenCovers.exists_isNConnected_nerve`): it induces bijections on `π_j` for `j < d` and
surjections on `π_d`, at all base points. In particular `X` is `j`-connected if and only if the
nerve is `j`-connected, for `j < d` (`TopComb.OpenCovers.isConnBelow_iff_nerve`).

There is no condition on the intersections of more than `d + 1` sets.

## References

* W.-T. Wu, *On a theorem of Leray*, Sci. Sinica 11 (1962).
* A. Björner, *Nerves, fibers and homotopy groups*, J. Combin. Theory Ser. A 102 (2003), 88–93.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, p. 1850.
-/

@[expose] public section

open Set Topology AbstractSimplicialComplex TauCeti.SetLike TopologicalSpace
open scoped ContinuousMap

namespace TopComb.OpenCovers

variable {X ι : Type*} [TopologicalSpace X] {A : ι → Set X} {hA : ∀ i, (A i).Nonempty}

/-- A map `p` from `X` to the nerve of a family `A` such that `x ∈ A i` whenever the `i`-th
coordinate of `p x` does not vanish is `d`-connected, if every nonempty intersection of `t` of the
sets `A i` is `(d - t)`-connected. -/
theorem isNConnected_of_coordinates {p : C(X, (nerve A hA).Realization)}
    (hp : ∀ x i, (p x).1 i ≠ 0 → x ∈ A i) {d : ℕ}
    (hconn : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      IsConnBelow (d + 1 - J.card) ↥(⋂ i ∈ J, A i)) : p.IsNConnected d where
  exists_joined y := by
    have hE : IsEmpty (Cube.boundary (Fin 0)) := ⟨fun ⟨_, i, _⟩ => i.elim0⟩
    obtain ⟨U, -, ⟨H⟩⟩ := exists_lift_cube hp (Nat.zero_le d) hconn (.const _ y)
      ⟨fun y => hE.elim y, continuous_of_const fun y => hE.elim y⟩ fun y => hE.elim y
    exact ⟨U 0, ⟨H.toHomotopy.evalAt 0⟩⟩
  injective k hk x a b := by
    induction a using Quotient.inductionOn with | h γ₀ => ?_
    induction b using Quotient.inductionOn with | h γ₁ => ?_
    intro hab
    obtain ⟨H⟩ := Quotient.exact hab
    refine Quotient.sound ?_
    let e := TauCeti.cubeSplitHomeomorph k
    have hbd : ∀ y ∈ Cube.boundary (Fin (k + 1)),
        (y 0 = 0 ∨ y 0 = 1) ∨ Fin.tail y ∈ Cube.boundary (Fin k) := fun y hy => by
      simpa using TauCeti.cubeSplitHomeomorph_mem_prodBoundary_iff.2 hy
    -- the maps `γ₀` and `γ₁` and the constant map on the boundary of the product
    let u : Cube.boundary (Fin (k + 1)) → X := fun y =>
      if (y.1 0 : ℝ) ≤ 1 / 2 then γ₀ (Fin.tail y.1) else γ₁ (Fin.tail y.1)
    have htail : Continuous fun y : Cube.boundary (Fin (k + 1)) => Fin.tail y.1 :=
      continuous_subtype_val.finTail
    have hu : Continuous u := by
      refine Continuous.if_le (γ₀.1.continuous.comp htail) (γ₁.1.continuous.comp htail)
        (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))
        continuous_const fun y hy => ?_
      have h1 : Fin.tail y.1 ∈ Cube.boundary (Fin k) := by
        refine (hbd y.1 y.2).resolve_left ?_
        rintro (h | h) <;> norm_num [h] at hy
      exact (γ₀.2 _ h1).trans (γ₁.2 _ h1).symm
    obtain ⟨U, hU, -⟩ := exists_lift_cube hp hk hconn
      (H.toContinuousMap.comp (e : C(_, _))) ⟨u, hu⟩ fun y => by
        have h1 : (H.toContinuousMap.comp (e : C(_, _))) y.1 = H (y.1 0, Fin.tail y.1) :=
          congrArg H (TauCeti.cubeSplitHomeomorph_apply y.1)
        rw [h1]
        change p (u y) = _
        rcases hbd y.1 y.2 with (h | h) | h
        · rw [h, H.apply_zero]
          refine Eq.trans ?_ (GenLoop.map_apply p rfl _ _).symm
          simp only [u, h]
          norm_num
        · rw [h, H.apply_one]
          refine Eq.trans ?_ (GenLoop.map_apply p rfl _ _).symm
          simp only [u, h]
          norm_num
        · rw [H.eq_fst _ h]
          refine Eq.trans (congrArg p ?_) (GenLoop.map_apply p rfl _ _).symm
          simp only [u]
          split_ifs
          · rfl
          · exact (γ₁.2 _ h).trans (γ₀.2 _ h).symm
    have hmem : ∀ q : unitInterval × (Fin k → unitInterval),
        q ∈ TauCeti.Cube.prodBoundary (Fin k) → e.symm q ∈ Cube.boundary (Fin (k + 1)) :=
      fun q hq => TauCeti.cubeSplitHomeomorph_symm_mem_boundary hq
    have hUq : ∀ q (hq : q ∈ TauCeti.Cube.prodBoundary (Fin k)),
        U (e.symm q) = if (q.1 : ℝ) ≤ 1 / 2 then γ₀ q.2 else γ₁ q.2 := fun q hq => by
      refine (hU ⟨_, hmem q hq⟩).trans ?_
      simp [u, e]
    refine ⟨⟨⟨U.comp (e.symm : C(_, _)), fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
    · refine (hUq (0, y) (TauCeti.Cube.mem_prodBoundary_iff.2 (.inl (.inl rfl)))).trans ?_
      norm_num
    · refine (hUq (1, y) (TauCeti.Cube.mem_prodBoundary_iff.2 (.inl (.inr rfl)))).trans ?_
      norm_num
    · refine (hUq (t, y) (TauCeti.Cube.mem_prodBoundary_iff.2 (.inr hy))).trans ?_
      split_ifs
      · rfl
      · exact (γ₁.2 _ hy).trans (γ₀.2 _ hy).symm
  surjective k hk x c := by
    induction c using Quotient.inductionOn with | h γ => ?_
    obtain ⟨U, hU, hUγ⟩ := exists_lift_cube hp hk hconn γ.1 (.const _ x)
      fun y => (γ.2 y.1 y.2).symm
    let γ' : GenLoop (Fin k) X x := ⟨U, fun y hy => hU ⟨y, hy⟩⟩
    have h1 : (GenLoop.map p rfl γ').1 = p.comp U :=
      ContinuousMap.ext fun y => GenLoop.map_apply p rfl γ' y
    have h2 : (GenLoop.map p rfl γ').1.HomotopicRel γ.1 (Cube.boundary (Fin k)) := by rwa [h1]
    exact ⟨⟦γ'⟧, Quotient.sound h2⟩

/-- An open cover of a paracompact Hausdorff space by nonempty sets has a map to the realization of
the nerve such that `x` lies in all sets whose coordinate does not vanish at the image of `x`. -/
theorem exists_map_nerve [T2Space X] [ParacompactSpace X] (hA : ∀ i, (A i).Nonempty)
    (hopen : ∀ i, IsOpen (A i)) (hcover : ⋃ i, A i = univ) :
    ∃ p : C(X, (nerve A hA).Realization), ∀ x i, (p x).1 i ≠ 0 → x ∈ A i := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ A hopen hcover.ge
  have hle : Nerve.partitionNerve ρ ≤ nerve A hA := by
    rintro J ⟨hJ, ⟨x, -, hx⟩ | ⟨i, rfl⟩⟩
    · exact ⟨hJ, x, mem_iInter₂.2 fun i hi =>
        Nerve.mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport x).1 (hx hi))⟩
    · exact (nerve A hA).singleton_mem i
  refine ⟨(⟨realizationMap hle, continuous_realizationMap hle⟩ : C(_, _)).comp
    (Nerve.partitionNerveMap ρ), fun x i hi => Nerve.mem_of_isSubordinate ρ hρ (i := i) ?_⟩
  rw [← Nerve.partitionNerveMap_apply]
  rwa [ContinuousMap.comp_apply, ContinuousMap.coe_mk, realizationMap_val] at hi

/-- **The connectivity version of the nerve theorem for open covers** (A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, p. 1850; W.-T. Wu, *On a theorem of Leray*, 1962): let a
paracompact Hausdorff space `X` be the union of nonempty open sets `A i` such that every nonempty
intersection of `t` of them is `(d - t)`-connected. Then there is a `d`-connected map from `X` to
the realization of the nerve. -/
theorem exists_isNConnected_nerve [T2Space X] [ParacompactSpace X] (hA : ∀ i, (A i).Nonempty)
    (hopen : ∀ i, IsOpen (A i)) (hcover : ⋃ i, A i = univ) {d : ℕ}
    (hconn : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      IsConnBelow (d + 1 - J.card) ↥(⋂ i ∈ J, A i)) :
    ∃ p : C(X, (nerve A hA).Realization), p.IsNConnected d := by
  obtain ⟨p, hp⟩ := exists_map_nerve hA hopen hcover
  exact ⟨p, isNConnected_of_coordinates hp hconn⟩

/-- Under the hypotheses of `TopComb.OpenCovers.exists_isNConnected_nerve`, the space is
`(m - 1)`-connected if and only if the nerve is, for `m ≤ d`. -/
theorem isConnBelow_iff_nerve [T2Space X] [ParacompactSpace X] (hA : ∀ i, (A i).Nonempty)
    (hopen : ∀ i, IsOpen (A i)) (hcover : ⋃ i, A i = univ) {d : ℕ}
    (hconn : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      IsConnBelow (d + 1 - J.card) ↥(⋂ i ∈ J, A i)) {m : ℕ} (hm : m ≤ d) :
    IsConnBelow m X ↔ IsConnBelow m (nerve A hA).Realization := by
  obtain ⟨p, hp⟩ := exists_isNConnected_nerve hA hopen hcover hconn
  exact isConnBelow_iff_of_isNConnected hp hm

end TopComb.OpenCovers
