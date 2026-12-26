module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
public import TopComb.CellPosets.SphericalIntervals
public import TopComb.CohenMacaulay.Poset
public import TopComb.CohenMacaulay.Shellable
public import TopComb.CW.BarycentricSubdivision
public import TopComb.Nerve.FiberLemma

/-!
# CW posets

A. Björner calls a poset `P` with least element `⊥` a *CW poset* if it has a further element and if
for every `x > ⊥` the order complex of the open interval `(⊥, x)` is homeomorphic to a sphere. The
finite CW posets are the face posets of the finite regular CW complexes, where the empty face is
added as the least element.

* `TopComb.CellPosets.IsCWPoset`: the definition.
* `TopComb.CellPosets.lowerFrontierHomeomorph`: in a regular CW complex the order complex of the
  closed cells properly contained in a closed cell is homeomorphic to the boundary of this cell.
* `TopComb.CellPosets.hasSphericalLowerIntervals_facePoset`: so the face poset of a regular CW
  complex satisfies the condition on the lower intervals.
* `TopComb.CellPosets.isCWPoset_iff`: **a finite poset with least element is a CW poset if and only
  if its elements above `⊥` form the face poset of a nonempty finite regular CW complex.**
* `TopComb.CellPosets.exists_regular_sphere_of_isThinPoset`: **thin shellable posets are face posets
  of regular CW spheres.** Let `P` be a finite graded poset with least and greatest element in which
  every interval of rank two has four elements, and let the order complex of `P` without `⊥` and `⊤`
  be shellable. Then this order complex is a sphere with a regular CW structure whose face poset is
  `P` without `⊥` and `⊤`.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Function AbstractSimplicialComplex TauCeti
open Topology.RelCWComplex (openCell closedCell cellFrontier)
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)

universe u

namespace TopComb.CellPosets

/-- **CW posets** (A. Björner): a poset with least element `⊥` and a further element, such that for
every `x > ⊥` the order complex of the open interval between `⊥` and `x` is homeomorphic to a
sphere. For `n = 0` the sphere is empty; this is the case where `x` covers `⊥`. -/
def IsCWPoset (P : Type*) [PartialOrder P] [OrderBot P] : Prop :=
  Nontrivial P ∧ ∀ x : P, ⊥ < x → ∃ n : ℕ, Nonempty ((orderComplex (Ioo ⊥ x)).Realization ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- The elements below `q` in the poset without the least element. -/
def lowerIsoIoo {P : Type*} [PartialOrder P] [OrderBot P] (q : Ioi (⊥ : P)) :
    Iio q ≃o Ioo ⊥ q.1 where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The order complex of the empty poset is the sphere of dimension `-1`. -/
theorem nonempty_homeomorph_sphere_of_isEmpty (Q : Type*) [PartialOrder Q] [IsEmpty Q] :
    Nonempty ((orderComplex Q).Realization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  have hE : IsEmpty (orderComplex Q).Realization := ⟨fun x =>
    (mem_orderComplex_iff.mp (support_mem _ x)).1.elim fun p _ => isEmptyElim p⟩
  have hE' : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun x => by
    have hx := mem_sphere_zero_iff_norm.mp x.2
    rw [Subsingleton.elim x.1 0, norm_zero] at hx
    exact zero_ne_one hx⟩
  exact ⟨Homeomorph.empty⟩

/-- The condition of the definition for the poset without the least element. -/
theorem hasSphericalLowerIntervals_iff {P : Type*} [PartialOrder P] [OrderBot P] :
    HasSphericalLowerIntervals (Ioi (⊥ : P)) ↔ ∀ x : P, ⊥ < x → ∃ n : ℕ,
      Nonempty ((orderComplex (Ioo ⊥ x)).Realization ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  classical
  constructor
  · intro h x hx
    obtain ⟨n, ⟨e⟩⟩ := h ⟨x, hx⟩
    exact ⟨n, ⟨(Nerve.orderComplexHomeomorphOfOrderIso (lowerIsoIoo ⟨x, hx⟩)).symm.trans e⟩⟩
  · intro h q
    obtain ⟨n, ⟨e⟩⟩ := h q.1 q.2
    exact ⟨n, ⟨(Nerve.orderComplexHomeomorphOfOrderIso (lowerIsoIoo q)).trans e⟩⟩

theorem HasSphericalLowerIntervals.of_orderIso {Q Q' : Type*} [PartialOrder Q] [PartialOrder Q']
    (h : HasSphericalLowerIntervals Q) (e : Q ≃o Q') : HasSphericalLowerIntervals Q' := by
  classical
  intro q
  obtain ⟨n, ⟨f⟩⟩ := h (e.symm q)
  let g : Iio (e.symm q) ≃o Iio q :=
    { toFun := fun p => ⟨e p.1, (e.lt_symm_apply).mp p.2⟩
      invFun := fun p => ⟨e.symm p.1, e.symm.lt_iff_lt.mpr p.2⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p.1)
      right_inv := fun p => Subtype.ext (e.apply_symm_apply p.1)
      map_rel_iff' := e.le_iff_le }
  exact ⟨n, ⟨(Nerve.orderComplexHomeomorphOfOrderIso g).symm.trans f⟩⟩

/-! ### The face poset of a regular CW complex -/

section FacePoset

open TopComb.CW TopComb.CW.FacePoset

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]
  [IsRegularCW (univ : Set X)]

/-- The boundary of a closed cell consists of the simplices of smaller cells. -/
theorem realizationHomeomorph_mem_cellFrontier_iff (x : (orderComplex (FacePoset X)).Realization)
    (F : FacePoset X) :
    realizationHomeomorph X x ∈ cellFrontier F.dim F.cell ↔ ∀ e, x.1 e ≠ 0 → e < F := by
  constructor
  · intro hx e he
    have h1 : ∀ e, x.1 e ≠ 0 → e ≤ F := (realizationHomeomorph_mem_iff x F).mp
      (F.closedCell_cell ▸ RelCWComplex.cellFrontier_subset_closedCell _ _ hx)
    refine (h1 e he).lt_of_ne ?_
    rintro rfl
    have htop : top x = e := le_antisymm (h1 _ (isGreatest_top x).1) ((isGreatest_top x).2 he)
    have h2 := cellInv_mem_ball _ (htop ▸ realizationMap_mem_openCell x :
      realizationMap x ∈ openCell e.dim e.cell)
    have h3 := cellInv_mem_sphere _ hx
    rw [realizationHomeomorph_apply, mem_sphere_zero_iff_norm] at h3
    exact (mem_ball_zero_iff.mp h2).ne h3
  · intro h
    exact subset_cellFrontier_of_lt (h _ (isGreatest_top x).1)
      ((realizationHomeomorph_mem_iff x _).mpr fun e he => (isGreatest_top x).2 he)

/-- The boundary of a closed cell of a regular CW complex is a sphere. -/
def frontierHomeomorph {n : ℕ} (i : RelCWComplex.cell (univ : Set X) n) :
    cellFrontier n i ≃ₜ sphere (0 : Fin n → ℝ) 1 where
  toFun x := ⟨cellInv n i x.1, cellInv_mem_sphere i x.2⟩
  invFun v := ⟨RelCWComplex.map n i v.1, v.1, v.2, rfl⟩
  left_inv x := Subtype.ext
    (map_cellInv i (RelCWComplex.cellFrontier_subset_closedCell _ _ x.2))
  right_inv v := Subtype.ext (cellInv_map i (sphere_subset_closedBall v.2))
  continuous_toFun := Continuous.subtype_mk (((continuousOn_cellInv i).mono
    (RelCWComplex.cellFrontier_subset_closedCell _ _)).domRestrict) _
  continuous_invFun := Continuous.subtype_mk (((RelCWComplex.continuousOn n i).mono
    sphere_subset_closedBall).domRestrict) _

/-- **The boundary of a cell.** The order complex of the closed cells that are properly contained in
`F` is homeomorphic to the boundary of `F`. -/
def lowerFrontierHomeomorph (F : FacePoset X) :
    (orderComplex (Iio F)).Realization ≃ₜ cellFrontier F.dim F.cell :=
  letI := Classical.decEq (FacePoset X)
  ((Nerve.orderComplexHomeomorph (OrderEmbedding.subtype (· ∈ Iio F))).trans
    (Nerve.polyHomeomorph _ (K := orderComplex (FacePoset X)) fun _ h => h.1)).trans
      ((realizationHomeomorph X).subtype fun x => by
        rw [realizationHomeomorph_mem_cellFrontier_iff]
        have h1 : x.1.support ∈ orderComplex (FacePoset X) := support_mem _ x
        have h2 : range (OrderEmbedding.subtype (· ∈ Iio F)) = Iio F := Subtype.range_coe
        change (x.1.support ∈ orderComplex (FacePoset X) ∧
          (x.1.support : Set (FacePoset X)) ⊆ _) ↔ _
        rw [h2, and_iff_right h1]
        exact ⟨fun h e he => h (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr he)),
          fun h e he => h e (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp he))⟩)

variable (X) in
/-- The face poset of a regular CW complex has spherical lower intervals. -/
theorem hasSphericalLowerIntervals_facePoset : HasSphericalLowerIntervals (FacePoset X) := fun F =>
  ⟨F.dim, ⟨(lowerFrontierHomeomorph F).trans
    ((frontierHomeomorph F.cell).trans (sphereNormHomeomorph F.dim).symm)⟩⟩

end FacePoset

/-- **Björner's characterization of the face posets of regular CW complexes** (A. Björner, *Posets,
regular CW complexes and Bruhat order*, 1984). A finite poset with least element is a CW poset if
and only if the elements above the least element form the face poset of a nonempty finite regular CW
complex. -/
theorem isCWPoset_iff {P : Type u} [PartialOrder P] [OrderBot P] [Finite P] :
    IsCWPoset P ↔ ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CWComplex (univ : Set X)), Nonempty X ∧ CW.IsRegularCW (univ : Set X) ∧
        RelCWComplex.Finite (univ : Set X) ∧ Nonempty (Ioi (⊥ : P) ≃o CW.FacePoset X) := by
  classical
  constructor
  · rintro ⟨hne, h⟩
    have := Fintype.ofFinite (Ioi (⊥ : P))
    obtain ⟨C, hreg, hfin, φ, -⟩ := exists_isRegularCW (hasSphericalLowerIntervals_iff.mpr h)
    obtain ⟨x, hx⟩ := exists_ne (⊥ : P)
    exact ⟨_, _, inferInstance, C,
      ⟨(orderComplex (Ioi (⊥ : P))).vertex ⟨x, bot_lt_iff_ne_bot.mpr hx⟩⟩, hreg, hfin, ⟨φ⟩⟩
  · rintro ⟨X, _, _, _, ⟨x⟩, _, -, ⟨φ⟩⟩
    refine ⟨⟨(φ.symm (CW.FacePoset.carrier x)).1, ⊥,
      (φ.symm (CW.FacePoset.carrier x)).2.ne'⟩, hasSphericalLowerIntervals_iff.mp ?_⟩
    exact (hasSphericalLowerIntervals_facePoset X).of_orderIso φ.symm

/-! ### Thin shellable posets -/

section Shellable

variable {P : Type u} [PartialOrder P] [BoundedOrder P]

/-- The open interval below `x` in the closed interval. -/
def iooIccIso (x : P) [Fact (⊥ ≤ x)] : Ioo (⊥ : Icc ⊥ x) ⊤ ≃o Ioo ⊥ x where
  toFun p := ⟨p.1.1, p.2.1, p.2.2⟩
  invFun p := ⟨⟨p.1, p.2.1.le, p.2.2.le⟩, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The elements below `q` in the proper part. -/
def lowerProperIso (q : Ioo (⊥ : P) ⊤) : Iio q ≃o Ioo ⊥ q.1 where
  toFun p := ⟨p.1.1, p.1.2.1, p.2⟩
  invFun p := ⟨⟨p.1, p.2.1, p.2.2.trans q.2.2⟩, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- In a poset whose order complex is shellable, the order complex of the elements below `q` is
shellable, if there are such elements. -/
theorem exists_isShellable_Iio {Q : Type*} [PartialOrder Q] {d : ℕ}
    (hQ : (orderComplex Q).IsShellable d) (q : Q) (hq : (Iio q).Nonempty) :
    ∃ e, (orderComplex (Iio q)).IsShellable e := by
  classical
  have hQ' := (AbstractSimplicialComplex.isShellable_def _ d).mp hQ
  have hcard : ∀ τ ∈ orderComplex Q, τ.card ≤ d + 1 := fun τ hτ => hQ'.isPure.card_le hτ
  obtain ⟨σ, hσ⟩ := exists_link_eq_Iio hcard q
  have hmap : (orderComplex Q).toPreAbstractSimplicialComplex.link σ =
      (orderComplex (Iio q)).toPreAbstractSimplicialComplex.map Subtype.val := by
    rw [hσ]
    refine SetLike.ext fun τ => ?_
    rw [Order.mem_map_orderComplex_subtype_iff]
    exact Iff.rfl
  obtain ⟨p, hp⟩ := hq
  have hσd : σ.card ≤ d := by
    have hmem : {p} ∈ (orderComplex Q).toPreAbstractSimplicialComplex.link σ := by
      rw [hσ]
      exact ⟨(orderComplex Q).singleton_mem p, by simpa using hp⟩
    obtain ⟨-, hdis, hu⟩ := PreAbstractSimplicialComplex.mem_link.mp hmem
    have := hcard _ hu
    rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton] at this
    omega
  have h := isShellable_link hQ' hσd
  rw [hmap, PreAbstractSimplicialComplex.isShellable_map_iff Subtype.val_injective] at h
  exact ⟨_, (AbstractSimplicialComplex.isShellable_def _ _).mpr h⟩

variable [GradeOrder ℕ P]

/-- The lower intervals in a thin shellable poset are spheres. -/
theorem hasSphericalLowerIntervals_of_isThinPoset (hP : Order.IsThinPoset P) {d : ℕ}
    (hshell : (orderComplex (Ioo (⊥ : P) ⊤)).IsShellable d) :
    HasSphericalLowerIntervals (Ioo (⊥ : P) ⊤) := by
  classical
  intro q
  by_cases hne : (Iio q).Nonempty
  · obtain ⟨e, he⟩ := exists_isShellable_Iio hshell q hne
    have he' : (orderComplex (Ioo ⊥ q.1)).IsShellable e :=
      (Order.OrderIso.isShellable_orderComplex_iff (lowerProperIso q)).mp he
    obtain ⟨p, hp⟩ := hne
    have hgrade : grade ℕ q.1 = grade ℕ (⊥ : P) + (e + 2) := by
      have h1 := Order.isPure_orderComplex_Ioo (⊥ : P) q.1
      have h2 := ((AbstractSimplicialComplex.isShellable_def _ e).mp he').isPure
      obtain ⟨τ, hτ, -, hc⟩ := PreAbstractSimplicialComplex.isPure_iff.mp h1 _
        ((orderComplex (Ioo ⊥ q.1)).singleton_mem ⟨p.1, p.2.1, hp⟩)
      obtain ⟨τ', hτ', -, hc'⟩ := PreAbstractSimplicialComplex.isPure_iff.mp h2 _
        ((orderComplex (Ioo ⊥ q.1)).singleton_mem ⟨p.1, p.2.1, hp⟩)
      have h3 := h1.card_le hτ'
      have h4 := h2.card_le hτ
      have h5 : grade ℕ (⊥ : P) < grade ℕ p.1 := grade_strictMono p.2.1
      have h6 : grade ℕ p.1 < grade ℕ q.1 := grade_strictMono (show p.1 < q.1 from hp)
      omega
    have : Fact ((⊥ : P) ≤ q.1) := ⟨bot_le⟩
    let _ : GradeOrder ℕ (Icc (⊥ : P) q.1) := Order.gradeOrderOrdConnected ordConnected_Icc
    obtain ⟨f⟩ := (hP.Icc (⊥ : P) q.1).nonempty_homeomorph_sphere_orderComplex_Ioo (d := e) hgrade
      ((Order.OrderIso.isShellable_orderComplex_iff (iooIccIso q.1)).mpr he')
    exact ⟨e + 1, ⟨(Nerve.orderComplexHomeomorphOfOrderIso
      ((lowerProperIso q).trans (iooIccIso q.1).symm)).trans f⟩⟩
  · have : IsEmpty (Iio q) := ⟨fun p => hne ⟨p.1, p.2⟩⟩
    exact ⟨0, nonempty_homeomorph_sphere_of_isEmpty _⟩

/-- **Thin shellable posets are face posets of regular CW spheres** (A. Björner, 1984; G. Danaraj
and V. Klee). Let `P` be a finite graded poset of rank `d + 2` with least and greatest element in
which every interval of rank two has four elements, and suppose that the order complex of the open
interval from `⊥` to `⊤` is shellable, for example by an EL- or a CL-labeling of `P`. Then this
order complex is homeomorphic to the sphere of dimension `d`, and it has the structure of a regular
CW complex whose face poset is the open interval. -/
theorem exists_regular_sphere_of_isThinPoset [Finite P] (hP : Order.IsThinPoset P) {d : ℕ}
    (hrank : grade ℕ (⊤ : P) = grade ℕ (⊥ : P) + (d + 2))
    (hshell : (orderComplex (Ioo (⊥ : P) ⊤)).IsShellable d) :
    Nonempty ((orderComplex (Ioo (⊥ : P) ⊤)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    ∃ _ : CWComplex (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      RelCWComplex.Finite (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      Nonempty (Ioo (⊥ : P) ⊤ ≃o CW.FacePoset (orderComplex (Ioo (⊥ : P) ⊤)).Realization) := by
  have := Fintype.ofFinite (Ioo (⊥ : P) ⊤)
  obtain ⟨C, h1, h2, φ, -⟩ :=
    exists_isRegularCW (hasSphericalLowerIntervals_of_isThinPoset hP hshell)
  exact ⟨hP.nonempty_homeomorph_sphere_orderComplex_Ioo hrank hshell, C, h1, h2, ⟨φ⟩⟩

end Shellable

end TopComb.CellPosets
