module

public import TopComb.CechBorel.CayleyPlane.ConnectingNaturality
public import TopComb.CechBorel.CayleyPlane.HopfSpaceRing
public import TopComb.CechBorel.InvolutionSquaresCone
public import TopComb.CechBorel.InvolutionSquaresMaps

/-!
# Functional squares

Let `f : S → T` be a map of compact Hausdorff spaces and `M` its mapping cylinder. A class
`w ∈ Ȟᴺ(S; ℤ₂)` is a functional square of `u ∈ Ȟⁿ(T; ℤ₂)`, `k + n = N + 1`, if `Sqᵏ x = δ w` for a
class `x ∈ Ȟⁿ(M, S; ℤ₂)` that restricts to `u` on `T` (`TopComb.Cech.IsFunctionalSquare`).

* `TopComb.Cech.IsFunctionalSquare.comp`: if `w` is a functional square of `u` for `f`, then `a^* w`
  is one for `f ∘ a`.
* `TopComb.Cech.exists_isFunctionalSquare`: functional squares exist if `f^* u = 0` and
  `Ȟᴺ⁺¹(T; ℤ₂) = 0`.
* `TopComb.Cech.IsFunctionalSquare.ne_zero_iff`: for a map of spheres `f : Sᴺ → Sⁿ`, `1 < n < N`,
  the square `Sqᵏ` on the mapping cone of `f` is nonzero if and only if the functional square of the
  generator is nonzero.
* `TopComb.Cech.sq_mapCone_ne_zero_iff_of_homotopic`: this property of `f` depends only on the free
  homotopy class; `TopComb.Cech.sq_mapCone_eq_zero_of_nullhomotopic`: the squares vanish for
  null-homotopic maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TopComb.Smith Module
open TauCeti TauCeti.MappingCylinder TopComb.MappingCylinder
open scoped unitInterval

namespace TopComb.Cech

section Cylinder

variable {S S' T : Type} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace T]
  {f : C(S, T)} {f' : C(S', T)} {a : C(S, S')}

/-- The map of mapping cylinders `M_f → M_{f'}` for `f = f' ∘ a`. -/
def cylinderMap (h : ∀ s, f' (a s) = f s) : C(MappingCylinder f, MappingCylinder f') :=
  MappingCylinder.lift ((mkCyl f').comp ⟨fun p => (p.1, a p.2), by fun_prop⟩) (mkBase f')
    fun s => (mkCyl_eq_mkBase_iff (f := f')).2 ⟨rfl, h s⟩

theorem cylinderMap_incl (h : ∀ s, f' (a s) = f s) (s : S) :
    cylinderMap h (incl f s) = incl f' (a s) := by
  rw [incl_apply, incl_apply, cylinderMap, lift_mkCyl]
  rfl

theorem cylinderMap_mkBase (h : ∀ s, f' (a s) = f s) (y : T) :
    cylinderMap h (mkBase f y) = mkBase f' y := MappingCylinder.lift_mkBase _ _

theorem range_incl_subset (h : ∀ s, f' (a s) = f s) :
    range (incl f) ⊆ cylinderMap h ⁻¹' range (incl f') := by
  rintro _ ⟨s, rfl⟩
  exact ⟨a s, (cylinderMap_incl h s).symm⟩

theorem cylinderBase_apply (n : ℕ)
    (x : RelCohomology (ZMod 2) (MappingCylinder f) (range (incl f)) n) :
    (cylinderBase f (fieldCoeff.{0, 0} (ZMod 2)) n).hom x =
      relPull (ZMod 2) (mkBase f).continuous (empty_subset _) n x := by
  change relPull (ZMod 2) _ _ n ((cohomologyMapOfSubset PUnit.{1} .rel
    (empty_subset (range (incl f))) (fieldCoeff.{0, 0} (ZMod 2)) n).hom x) = _
  rw [← KTheory.relForget_eq]
  exact relPull_relPull _ _ _ (fun _ => rfl) _ _ _ x

theorem cylinderBase_cylinderMap (h : ∀ s, f' (a s) = f s) (n : ℕ)
    (x : RelCohomology (ZMod 2) (MappingCylinder f') (range (incl f')) n) :
    (cylinderBase f (fieldCoeff.{0, 0} (ZMod 2)) n).hom
        (relPull (ZMod 2) (cylinderMap h).continuous (range_incl_subset h) n x) =
      (cylinderBase f' (fieldCoeff.{0, 0} (ZMod 2)) n).hom x := by
  rw [cylinderBase_apply, cylinderBase_apply]
  exact relPull_relPull _ _ _ (cylinderMap_mkBase h) _ _ _ x

variable [T2Space S] [T2Space S'] [T2Space T]

theorem relPull_cylinderConnecting (h : ∀ s, f' (a s) = f s) (n : ℕ)
    (w : RelCohomology (ZMod 2) S' ∅ n) :
    relPull (ZMod 2) (cylinderMap h).continuous (range_incl_subset h) (n + 1)
        ((cylinderConnecting f' (fieldCoeff.{0, 0} (ZMod 2)) n).hom w) =
      (cylinderConnecting f (fieldCoeff.{0, 0} (ZMod 2)) n).hom
        (relPull (ZMod 2) a.continuous (empty_subset _) n w) := by
  let g : range (incl f) → range (incl f') := fun x =>
    faceHomeomorph f' (a ((faceHomeomorph f).symm x))
  have hg : Continuous g := (faceHomeomorph f').continuous.comp
    (a.continuous.comp (faceHomeomorph f).symm.continuous)
  have hfg : ∀ x : range (incl f), (g x : MappingCylinder f') = cylinderMap h x := fun x => by
    obtain ⟨s, rfl⟩ := (faceHomeomorph f).surjective x
    change (faceHomeomorph f' (a ((faceHomeomorph f).symm _)) : MappingCylinder f') = _
    rw [Homeomorph.symm_apply_apply]
    exact (cylinderMap_incl h s).symm
  refine (relPull_closedConnecting (R := ZMod 2) isClosedEmbedding_incl.isClosed_range
    isClosedEmbedding_incl.isClosed_range (cylinderMap h).continuous (range_incl_subset h) hg hfg n
      _).trans (congrArg _ ?_)
  have hc := a.continuous.comp (faceHomeomorph f).symm.continuous
  refine (relPull_relPull hg (faceHomeomorph f').symm.continuous hc (fun x => ?_)
    (empty_subset _) (empty_subset _) (empty_subset _) w).trans
      (relPull_relPull (faceHomeomorph f).symm.continuous a.continuous hc (fun _ => rfl)
        (empty_subset _) (empty_subset _) (empty_subset _) w).symm
  exact (faceHomeomorph f').symm_apply_apply _

end Cylinder

section Functional

variable {S S' T : Type} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace T]
  [T2Space S] [CompactSpace S] [T2Space S'] [CompactSpace S'] [T2Space T] [CompactSpace T]
  {k n N : ℕ}

/-- **Functional squares**: `w ∈ Ȟᴺ(S; ℤ₂)` is a functional `Sqᵏ` of `u ∈ Ȟⁿ(T; ℤ₂)` for
`f : S → T`, `k + n = N + 1`, if there is `x ∈ Ȟⁿ(M_f, S; ℤ₂)` that restricts to `u` on `T` and
satisfies `Sqᵏ x = δ w`. -/
def IsFunctionalSquare (f : C(S, T)) (h : k + n = N + 1) (u : CohomologyGroup (ZMod 2) T n)
    (w : CohomologyGroup (ZMod 2) S N) : Prop :=
  ∃ x : RelCohomology (ZMod 2) (MappingCylinder f) (range (incl f)) n,
    (cylinderBase f (fieldCoeff.{0, 0} (ZMod 2)) n).hom x = u ∧
      (sq (range (incl f)) k n (N + 1) h).hom x =
        (cylinderConnecting f (fieldCoeff.{0, 0} (ZMod 2)) N).hom w

omit [CompactSpace S] [CompactSpace S'] [CompactSpace T] in
/-- **Naturality of functional squares** in the source. -/
theorem IsFunctionalSquare.comp {f : C(S, T)} {f' : C(S', T)} {h : k + n = N + 1}
    {u : CohomologyGroup (ZMod 2) T n} {w : CohomologyGroup (ZMod 2) S' N}
    (hw : IsFunctionalSquare f' h u w) (a : C(S, S')) (ha : ∀ s, f' (a s) = f s) :
    IsFunctionalSquare f h u (groupMap a.continuous N w) := by
  obtain ⟨x, hx, hs⟩ := hw
  refine ⟨relPull (ZMod 2) (cylinderMap ha).continuous (range_incl_subset ha) n x,
    (cylinderBase_cylinderMap ha n x).trans hx, ?_⟩
  refine (cohomologyMap_sq (cylinderMap ha).continuous (range_incl_subset ha) k n _ h x).symm.trans
    ((congrArg _ hs).trans ?_)
  exact relPull_cylinderConnecting ha N w

/-- **Existence of functional squares.** -/
theorem exists_isFunctionalSquare (f : C(S, T)) (h : k + n = N + 1)
    (hT : Subsingleton (CohomologyGroup (ZMod 2) T (N + 1))) (u : CohomologyGroup (ZMod 2) T n)
    (hu : groupMap f.continuous n u = 0) : ∃ w, IsFunctionalSquare f h u w := by
  obtain ⟨x, hx⟩ := (exact_cylinder₁ f (fieldCoeff.{0, 0} (ZMod 2)) n u).1 hu
  obtain ⟨w, hw⟩ := (exact_cylinder₃ f (fieldCoeff.{0, 0} (ZMod 2)) N
    ((sq (range (incl f)) k n (N + 1) h).hom x)).1 (@Subsingleton.elim _ hT _ _)
  exact ⟨w, x, hx, hw.symm⟩

end Functional

section Spheres

open CechBorel

theorem subsingleton_unitSphere {N i : ℕ} (h0 : i ≠ 0) (h : i ≠ N) :
    Subsingleton (CohomologyGroup (ZMod 2) (UnitSphere (N + 1)) i) := by
  obtain ⟨h1, h2⟩ := finrank_sphere (Homeomorph.refl (UnitSphere (N + 1))) i
  refine finrank_zero_iff.1 (h2.trans ?_)
  rw [sphereRank, ite_eq_right (Nat.succ_ne_zero N), ite_eq_right h0,
    ite_eq_right (by omega)]

theorem finrank_unitSphere {N : ℕ} (h0 : N ≠ 0) :
    finrank (ZMod 2) (CohomologyGroup (ZMod 2) (UnitSphere (N + 1)) N) = 1 := by
  refine (finrank_sphere (Homeomorph.refl (UnitSphere (N + 1))) N).2.trans ?_
  rw [sphereRank, ite_eq_right (Nat.succ_ne_zero N), ite_eq_right h0, ite_eq_left rfl]

/-- The generator of `Ȟᴺ(Sᴺ; ℤ₂) ≅ ℤ₂`. -/
theorem exists_sphereGenerator {N : ℕ} (h0 : N ≠ 0) :
    ∃ g : CohomologyGroup (ZMod 2) (UnitSphere (N + 1)) N, g ≠ 0 ∧ ∀ y, y = 0 ∨ y = g := by
  obtain ⟨g, hg, h⟩ := finrank_eq_one_iff'.1 (finrank_unitSphere h0)
  refine ⟨g, hg, fun y => ?_⟩
  obtain ⟨c, rfl⟩ := h y
  have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hc c with rfl | rfl
  · exact Or.inl (zero_smul _ _)
  · exact Or.inr (one_smul _ _)

variable {k n N : ℕ} (hn : 2 ≤ n) (hN : n < N) (h : k + n = N + 1)

include hn hN in
/-- **The square on the mapping cone and the functional square**: for `f : Sᴺ → Sⁿ`, `1 < n < N`,
let `w` be a functional `Sqᵏ` of the generator `u` of `Ȟⁿ(Sⁿ; ℤ₂)`. Then `Sqᵏ` is nonzero on `Ȟⁿ` of
the mapping cone of `f` if and only if `w ≠ 0`. -/
theorem IsFunctionalSquare.ne_zero_iff {f : C(UnitSphere (N + 1), UnitSphere (n + 1))}
    {u : CohomologyGroup (ZMod 2) (UnitSphere (n + 1)) n} (hu : u ≠ 0)
    {w : CohomologyGroup (ZMod 2) (UnitSphere (N + 1)) N} (hw : IsFunctionalSquare f h u w) :
    sq (∅ : Set (MapCone f)) k n (N + 1) h ≠ 0 ↔ w ≠ 0 := by
  let M := fieldCoeff.{0, 0} (ZMod 2)
  rw [sq_mapCone_ne_zero_iff f (by omega) h]
  obtain ⟨x, hx, hs⟩ := hw
  -- `δ` is injective, since `Ȟᴺ(Sⁿ) = 0`
  have h1 : ∀ w', (cylinderConnecting f M N).hom w' = 0 → w' = 0 := fun w' h0 => by
    have := subsingleton_unitSphere (N := n) (i := N) (by omega) (by omega)
    obtain ⟨z, rfl⟩ := (exact_cylinder₂ f M N w').1 h0
    rw [Subsingleton.elim z 0, map_zero]
  -- the restriction to `Sⁿ` is injective, since `Ȟⁿ⁻¹(Sᴺ) = 0`
  have h2 : ∀ x', (cylinderBase f M n).hom x' = 0 → x' = 0 := fun x' h0 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have := subsingleton_unitSphere (N := N) (i := i) (by omega) (by omega)
    obtain ⟨z, rfl⟩ := (exact_cylinder₃ f M i x').1 h0
    rw [Subsingleton.elim z 0, map_zero]
  constructor
  · rintro h0 rfl
    refine h0 (ModuleCat.hom_ext (LinearMap.ext fun x' => ?_))
    obtain ⟨g, -, hg⟩ := exists_sphereGenerator (N := n) (by omega)
    have hx' : x' = 0 ∨ x' = x := by
      rcases hg ((cylinderBase f M n).hom x') with h3 | h3
      · exact Or.inl (h2 _ h3)
      · refine Or.inr (sub_eq_zero.1 (h2 _ ?_))
        rw [map_sub, h3, hx, (hg u).resolve_left hu, sub_self]
    rcases hx' with rfl | rfl
    · exact map_zero _
    · exact hs.trans (map_zero _)
  · intro h0 h3
    refine h0 (h1 w (hs.symm.trans ?_))
    rw [h3]
    rfl

include hN in
/-- Every map `S → Sⁿ`, `n < N`, with `Ȟⁿ(S; ℤ₂) = 0` has functional squares. -/
theorem exists_isFunctionalSquare_sphere {S : Type} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] (hS : Subsingleton (CohomologyGroup (ZMod 2) S n)) (f : C(S, UnitSphere (n + 1)))
    (u : CohomologyGroup (ZMod 2) (UnitSphere (n + 1)) n) : ∃ w, IsFunctionalSquare f h u w :=
  exists_isFunctionalSquare f h (subsingleton_unitSphere (by omega) (by omega)) u
    (Subsingleton.elim _ _)

include hn hN in
/-- **Homotopy invariance**: whether `Sqᵏ` is nonzero on `Ȟⁿ` of the mapping cone of a map
`f : Sᴺ → Sⁿ`, `1 < n < N`, depends only on the free homotopy class of `f`. -/
theorem sq_mapCone_ne_zero_iff_of_homotopic {f g : C(UnitSphere (N + 1), UnitSphere (n + 1))}
    (hfg : f.Homotopic g) : sq (∅ : Set (MapCone f)) k n (N + 1) h ≠ 0 ↔
      sq (∅ : Set (MapCone g)) k n (N + 1) h ≠ 0 := by
  obtain ⟨F⟩ := hfg
  obtain ⟨u, hu, -⟩ := exists_sphereGenerator (N := n) (by omega)
  have hS : Subsingleton (CohomologyGroup (ZMod 2) (I × UnitSphere (N + 1)) n) := by
    have := subsingleton_unitSphere (N := N) (i := n) (by omega) (by omega)
    refine ⟨fun x y => ?_⟩
    have h1 : Continuous fun s : UnitSphere (N + 1) => ((0 : I), s) := by fun_prop
    have h2 : Continuous fun p : I × UnitSphere (N + 1) => ((0 : I), p.2) := by fun_prop
    have key : ∀ z : CohomologyGroup (ZMod 2) (I × UnitSphere (N + 1)) n, z =
        groupMap continuous_snd n (groupMap h1 n z) := fun z => by
      refine .trans ?_ (relPull_relPull (R := ZMod 2) continuous_snd h1 h2 (fun _ => rfl)
        (empty_subset _) (empty_subset _) (empty_subset _) z).symm
      refine (relPull_eq_self continuous_id (fun _ => rfl) (empty_subset _) z).symm.trans
        (KTheory.relPull_eq_of_homotopy h2 continuous_id
        (fun q : I × I × UnitSphere (N + 1) => (q.1 * q.2.1, q.2.2)) (by fun_prop)
        (fun q => by rw [zero_mul]) (fun q => by rw [one_mul]; rfl)
        (A := ∅) (B := ∅) (fun _ _ h => h.elim)
        (empty_subset _) (empty_subset _) z).symm
    rw [key x, key y, Subsingleton.elim (groupMap h1 n x) (groupMap h1 n y)]
  obtain ⟨w, hw⟩ := exists_isFunctionalSquare_sphere hN h hS F.toContinuousMap u
  let a : I → C(UnitSphere (N + 1), I × UnitSphere (N + 1)) := fun t => ⟨fun s => (t, s), by
    fun_prop⟩
  rw [(hw.comp (a 0) F.map_zero_left).ne_zero_iff hn hN h hu,
    (hw.comp (a 1) F.map_one_left).ne_zero_iff hn hN h hu]
  let G : (a 0).Homotopy (a 1) :=
    { toFun := id
      continuous_toFun := continuous_id
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  have e := cohomologyMap_eq_of_homotopy (k := .rel) (M := fieldCoeff.{0, 0} (ZMod 2)) (n := N) G
    (A := ∅) (B := ∅) (fun _ _ h => h.elim) (empty_subset _) (empty_subset _)
  have e' : groupMap (R := ZMod 2) (a 0).continuous N w = groupMap (a 1).continuous N w :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) w
  rw [e']

include hn hN in
/-- **The squares on the mapping cone of a null-homotopic map** `Sᴺ → Sⁿ`, `1 < n < N`, vanish. -/
theorem sq_mapCone_eq_zero_of_nullhomotopic {f : C(UnitSphere (N + 1), UnitSphere (n + 1))}
    (hf : f.Nullhomotopic) : sq (∅ : Set (MapCone f)) k n (N + 1) h = 0 := by
  obtain ⟨y, hy⟩ := hf
  by_contra h0
  refine (sq_mapCone_ne_zero_iff_of_homotopic hn hN h hy).1 h0 ?_
  obtain ⟨u, hu, -⟩ := exists_sphereGenerator (N := n) (by omega)
  have hS : ∀ i, i ≠ 0 → Subsingleton (CohomologyGroup (ZMod 2) PUnit.{1} i) := fun i hi => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    exact subsingleton_cohomology_of_contractibleSpace _ i
  have := hS N (by omega)
  obtain ⟨w, hw⟩ := exists_isFunctionalSquare_sphere hN h (hS n (by omega))
    (ContinuousMap.const PUnit.{1} y) u
  have h1 := (hw.comp (f := ContinuousMap.const (UnitSphere (N + 1)) y)
    (ContinuousMap.const _ PUnit.unit) fun _ => rfl).ne_zero_iff hn hN h hu
  rw [Subsingleton.elim w 0, map_zero] at h1
  by_contra h2
  exact h1.1 h2 rfl

end Spheres

end TopComb.Cech
