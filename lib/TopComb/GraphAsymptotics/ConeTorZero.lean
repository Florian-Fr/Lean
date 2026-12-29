module

public import TopComb.GraphAsymptotics.ConeTor

/-!
# The homology of iterated cones in degree zero

For a list `l` of vertices with pairwise disjoint sets of ends and for a letter module `M`, the
space `Tor_0(M)(c)` (`TopComb.GraphAsymptotics.coneTor` in degree zero) is computed here as a
quotient of `M(c)`: the relations are the images of the vertex maps `M(1) ^ K → M` for all vertices
of `l`.

## Main results

* `TopComb.GraphAsymptotics.range_vertexLinear`: the image of the vertex map is the sum of the
  images of the maps `x ↦ e_a x - e_b x` on the spaces `M(c - i)`, over all pairs `(a, b)` of ends
  of the vertex and all letters `i` of `c`.
* `TopComb.GraphAsymptotics.ker_coneTorZeroMk`: the kernel of the projection `M(c) → Tor_0(M)(c)`.
* `TopComb.GraphAsymptotics.coneTorZeroEquiv`: **`Tor_0` as a quotient**.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module HomologicalComplex

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

/-! ### The image of the vertex map -/

section Range

variable (v : ConeDatum X) (M : LetterModule X I F) {c : LetterContent X I}

/-- The map `x ↦ e_a x - e_b x` on the space `M(c - i)`, where `(a, b)` is the pair of ends with the
index `k`, and `e_a` adds the letter `i` at the end `a`. -/
def letterDiff (k : v.index) (i : LetterIndex c) : M.obj i.rest →ₗ[F] M.obj c :=
  (M.map (i.hom (v.pos k))).hom - (M.map (i.hom (v.neg k))).hom

theorem vertexLinear_single_incl [DecidableEq v.index] (k : v.index) (i : LetterIndex c)
    (x : M.obj i.rest) :
    vertexLinear v M c (Pi.single k (shiftIncl M i x)) = letterDiff v M k i x := by
  rw [vertexLinear_apply, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, actionMap_incl, actionMap_incl]
    rfl
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, map_zero, sub_zero]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- **The image of the vertex map** is the sum of the images of the maps `x ↦ e_a x - e_b x`. -/
theorem range_vertexLinear : LinearMap.range (vertexLinear v M c) =
    ⨆ (k : v.index) (i : LetterIndex c), LinearMap.range (letterDiff v M k i) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have h (k : v.index) (y : ShiftModule M c) : vertexLinear v M c (Pi.single k y) ∈
        ⨆ (k : v.index) (i : LetterIndex c), LinearMap.range (letterDiff v M k i) := by
      induction y using DirectSum.induction_on with
      | zero => rw [Pi.single_zero, map_zero]; exact zero_mem _
      | of i y =>
        refine Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem i ⟨y, ?_⟩)
        exact (vertexLinear_single_incl v M k i y).symm
      | add y z hy hz => rw [Pi.single_add, map_add]; exact add_mem hy hz
    rw [← Finset.univ_sum_single x, map_sum]
    exact sum_mem fun k _ => h k (x k)
  · refine iSup_le fun k => iSup_le fun i => ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, vertexLinear_single_incl v M k i x⟩

end Range

/-! ### The projection to `Tor_0` -/

/-- **The projection** `M(c) → Tor_0(M)(c)`. -/
def coneTorZeroMk (M : LetterModule X I F) (c : LetterContent X I) :
    (l : List (ConeDatum X)) → M.obj c →ₗ[F] ((coneTor l 0).obj M).obj c
  | [] => ((coneTorNilIso M).inv.app c).hom
  | v :: l => LinearMap.comp (M₂ := ((coneTor l 0).obj M).obj c)
      ((coneTorι l v M 0).app c).hom (coneTorZeroMk M c l)

variable (M : LetterModule X I F) (l : List (ConeDatum X)) {c d : LetterContent X I}

theorem coneTorZeroMk_surjective : Function.Surjective (coneTorZeroMk M c l) := by
  induction l with
  | nil => exact surjective_app (coneTorNilIso M).inv c
  | cons v l ih => exact (surjective_app (coneTorι l v M 0) c).comp ih

/-- The projection commutes with the letters at all ends that do not belong to a vertex of `l`. -/
theorem coneTorZeroMk_map (w : c ⟶ d) (hw : ∀ v ∈ l, ∀ h ∈ v.ends, w.word h = []) (x : M.obj c) :
    coneTorZeroMk M d l (M.map w x) = ((coneTor l 0).obj M).map w (coneTorZeroMk M c l x) := by
  induction l with
  | nil => exact ConcreteCategory.congr_hom ((coneTorNilIso M).inv.naturality w) x
  | cons v l ih =>
    have h1 := ConcreteCategory.congr_hom ((coneTorι l v M 0).naturality w) (coneTorZeroMk M c l x)
    rw [killEnds_obj_map w (hw v List.mem_cons_self)] at h1
    refine Eq.trans ?_ h1
    exact congrArg ((coneTorι l v M 0).app d) (ih fun u hu => hw u (List.mem_cons_of_mem _ hu))

/-- If the ends of `v` do not belong to a vertex of `l`, then the projection sends the image of the
vertex map for `v` on `M` onto the image of the vertex map on `Tor_0(M)`. -/
theorem map_range_vertexLinear {v : ConeDatum X} (hv : ∀ u ∈ l, Disjoint v.ends u.ends) :
    (LinearMap.range (vertexLinear v M c)).map (coneTorZeroMk M c l) =
      LinearMap.range (vertexLinear v ((coneTor l 0).obj M) c) := by
  rw [range_vertexLinear, range_vertexLinear]
  simp only [Submodule.map_iSup]
  refine iSup_congr fun k => iSup_congr fun i => ?_
  have h1 {h : X} (hh : h ∈ v.ends) (x : M.obj i.rest) :
      coneTorZeroMk M c l (M.map (i.hom h) x) =
        ((coneTor l 0).obj M).map (i.hom h) (coneTorZeroMk M i.rest l x) :=
    coneTorZeroMk_map M l _ (fun u hu y hy => by
      rw [LetterIndex.hom_word, ite_eq_right]
      rintro rfl
      exact Set.disjoint_left.1 (hv u hu) hh hy) x
  have h2 : (coneTorZeroMk M c l).comp (letterDiff v M k i) =
      (letterDiff v ((coneTor l 0).obj M) k i).comp (coneTorZeroMk M i.rest l) :=
    LinearMap.ext fun x => (map_sub (coneTorZeroMk M c l) _ _).trans
      (congrArg₂ (· - ·) (h1 (v.pos_mem k) x) (h1 (v.neg_mem k) x))
  rw [← LinearMap.range_comp, h2, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (coneTorZeroMk_surjective M l))]

variable {l}

/-- **The relations of `Tor_0`.** If the vertices of `l` have pairwise disjoint sets of ends, then
the kernel of the projection `M(c) → Tor_0(M)(c)` is the sum of the images of the vertex maps. -/
theorem ker_coneTorZeroMk (hl : l.Pairwise fun v u => Disjoint v.ends u.ends) :
    LinearMap.ker (coneTorZeroMk M c l) = ⨆ v ∈ l, LinearMap.range (vertexLinear v M c) := by
  induction l with
  | nil =>
    refine (LinearMap.ker_eq_bot.2 (injective_app (coneTorNilIso M).inv c)).trans ?_
    simp
  | cons v l ih =>
    rw [List.pairwise_cons] at hl
    have h1 : LinearMap.ker ((coneTorι l v M 0).app c).hom =
        LinearMap.range (vertexLinear v ((coneTor l 0).obj M) c) := by
      rw [← vertexMap_app_app]
      exact LinearMap.exact_iff.1 (function_exact_app (coneTor_cons_exact₂ l v M 0) c)
    have h2 : LinearMap.ker (coneTorZeroMk M c (v :: l)) =
        (LinearMap.ker ((coneTorι l v M 0).app c).hom).comap (coneTorZeroMk M c l) :=
      LinearMap.ker_comp _ _
    rw [h2, h1, ← map_range_vertexLinear M l hl.1, Submodule.comap_map_eq, ih hl.2]
    simp only [List.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]

/-- **`Tor_0` as a quotient**: if the vertices of `l` have pairwise disjoint sets of ends, then
`Tor_0(M)(c)` is the quotient of `M(c)` by the sum of the images of the vertex maps. -/
def coneTorZeroEquiv (hl : l.Pairwise fun v u => Disjoint v.ends u.ends) (c : LetterContent X I) :
    (M.obj c ⧸ ⨆ v ∈ l, LinearMap.range (vertexLinear v M c)) ≃ₗ[F] ((coneTor l 0).obj M).obj c :=
  (Submodule.quotEquivOfEq _ _ (ker_coneTorZeroMk M hl).symm).trans
    ((coneTorZeroMk M c l).quotKerEquivOfSurjective (coneTorZeroMk_surjective M l))

theorem letterDim_coneTor_zero (hl : l.Pairwise fun v u => Disjoint v.ends u.ends)
    (c : LetterContent X I) : letterDim ((coneTor l 0).obj M) c =
      finrank F (M.obj c ⧸ ⨆ v ∈ l, LinearMap.range (vertexLinear v M c)) :=
  (coneTorZeroEquiv M hl c).finrank_eq.symm

end TopComb.GraphAsymptotics
