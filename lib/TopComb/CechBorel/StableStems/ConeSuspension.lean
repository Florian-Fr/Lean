module

public import TopComb.CechBorel.StableStems.SegmentProducts

/-!
# The mapping cone of a suspension

Let `D` be the segment `[-1, 1]`. The reduced suspension of a pointed space `(S, s₀)` is described
by a map `a : D × S → S'` onto a pointed space `(S', s₀')` that collapses `∂D × S ∪ D × s₀` to the
base point and nothing else (`TopComb.Cech.IsSuspension`). Let `f : S → T` and `f' : S' → T'` be
maps of compact Hausdorff spaces such that `f'` is the suspension of `f`, that is,
`f'(a(d, s)) = b(d, f(s))` for the suspensions `a` and `b` of the source and of the target.

* `TopComb.Cech.coneSuspension`: the map `D × (T ∪_f CS) → T' ∪_{f'} CS'` of mapping cones. It is a
  suspension map up to the arc over the base point.
* `TopComb.Cech.sq_mapCone_suspension_ne_zero_iff`: `Sqᵏ` is nonzero on `Ȟⁿ` of the mapping cone of
  `f` if and only if it is nonzero on `Ȟⁿ⁺¹` of the mapping cone of `f'`, `n ≥ 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TopComb.Smith
open TauCeti TauCeti.MappingCylinder TopComb.MappingCylinder
open scoped unitInterval

namespace TopComb.Cech

/-- **The reduced suspension**: `a : D × S → S'`, `D = [-1, 1]`, is a map onto `S'` that collapses
`∂D × S ∪ D × s₀` to the point `s₀'` and is injective elsewhere. -/
structure IsSuspension {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (s₀ : S)
    (s₀' : S') (a : C(SegDisk × S, S')) : Prop where
  surjective : Function.Surjective a
  eq_base_iff : ∀ d s, a (d, s) = s₀' ↔ d ∈ unitDiskBoundary ℝ ∨ s = s₀
  injective : ∀ {p q}, a p = a q → a p ≠ s₀' → p = q

section Arc

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (f : C(S, T)) (s₀ : S)

/-- The arc `{[t, s₀]}` of the mapping cone `T ∪_f CS` over the point `s₀`. -/
def coneArcMap : C(I, MapCone f) := (toMapCone f).comp ((mkCyl f).comp ⟨fun t => (t, s₀), by
  fun_prop⟩)

theorem toMapCone_mkCyl_eq_iff {t t' : I} {s s' : S} :
    toMapCone f (mkCyl f (t, s)) = toMapCone f (mkCyl f (t', s')) ↔
      t = t' ∧ (s = s' ∨ t = 0 ∨ t = 1 ∧ f s = f s') := by
  rw [toMapCone_eq_iff, mkCyl_eq_mkCyl_iff, mkCyl_mem_range_incl_iff, mkCyl_mem_range_incl_iff]
  constructor
  · rintro ((⟨h, h'⟩ | ⟨h, h', h''⟩) | ⟨h, h'⟩)
    · exact ⟨h, Or.inl h'⟩
    · exact ⟨h.trans h'.symm, Or.inr (Or.inr ⟨h, h''⟩)⟩
    · exact ⟨h.trans h'.symm, Or.inr (Or.inl h)⟩
  · rintro ⟨rfl, h | h | ⟨h, h'⟩⟩
    · exact Or.inl (Or.inl ⟨rfl, h⟩)
    · exact Or.inr ⟨h, h⟩
    · exact Or.inl (Or.inr ⟨h, h, h'⟩)

theorem toMapCone_mkCyl_eq_mkBase_iff {t : I} {s : S} {y : T} :
    toMapCone f (mkCyl f (t, s)) = toMapCone f (mkBase f y) ↔ t = 1 ∧ f s = y := by
  rw [toMapCone_eq_iff, mkCyl_eq_mkBase_iff]
  exact or_iff_left fun h => mkBase_notMem_range_incl y h.2

theorem toMapCone_mkBase_eq_iff {y y' : T} :
    toMapCone f (mkBase f y) = toMapCone f (mkBase f y') ↔ y = y' := by
  rw [toMapCone_eq_iff, mkBase_inj]
  exact or_iff_left fun h => mkBase_notMem_range_incl y h.1

/-- Every point of the mapping cone comes from the cylinder or from the base. -/
theorem mapCone_ind {p : MapCone f → Prop} (cyl : ∀ t s, p (toMapCone f (mkCyl f (t, s))))
    (base : ∀ y, p (toMapCone f (mkBase f y))) (x : MapCone f) : p x := by
  obtain ⟨z, rfl⟩ := surjective_toMapCone f x
  induction z using MappingCylinder.ind with
  | cyl q => exact cyl q.1 q.2
  | base y => exact base y

theorem mkCyl_mem_arc {t : I} {s : S} : toMapCone f (mkCyl f (t, s)) ∈ range (coneArcMap f s₀) ↔
    s = s₀ ∨ t = 0 ∨ t = 1 ∧ f s = f s₀ := by
  constructor
  · rintro ⟨t', h⟩
    obtain ⟨rfl, h'⟩ := (toMapCone_mkCyl_eq_iff f).1 h
    exact h'.imp Eq.symm (Or.imp id (And.imp id Eq.symm))
  · exact fun h => ⟨t, (toMapCone_mkCyl_eq_iff f).2
      ⟨rfl, h.imp Eq.symm (Or.imp id (And.imp id Eq.symm))⟩⟩

theorem mkBase_mem_arc {y : T} : toMapCone f (mkBase f y) ∈ range (coneArcMap f s₀) ↔
    y = f s₀ := by
  constructor
  · rintro ⟨t', h⟩
    exact ((toMapCone_mkCyl_eq_mkBase_iff f).1 h).2.symm
  · rintro rfl
    exact ⟨1, (toMapCone_mkCyl_eq_mkBase_iff f).2 ⟨rfl, rfl⟩⟩

variable [CompactSpace S] [T2Space S] [CompactSpace T] [T2Space T]

omit [CompactSpace S] [CompactSpace T] in
theorem isClosedEmbedding_coneArcMap : IsClosedEmbedding (coneArcMap f s₀) :=
  (coneArcMap f s₀).continuous.isClosedEmbedding fun _ _ h => ((toMapCone_mkCyl_eq_iff f).1 h).1

/-- The squares on the mapping cone and on the pair of the mapping cone and an arc. -/
theorem sq_arc_ne_zero_iff {k n m : ℕ} (hn : n ≠ 0) (h : k + n = m) :
    sq (range (coneArcMap f s₀)) k n m h ≠ 0 ↔ sq (∅ : Set (MapCone f)) k n m h ≠ 0 := by
  have hc := isClosedEmbedding_coneArcMap f s₀
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (range (coneArcMap f s₀)) :=
    hc.isEmbedding.toHomeomorph.symm.contractibleSpace
  refine (sq_ne_zero_iff_of_bijective continuous_id (empty_subset _) h fun j hj => ?_).symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [cohomologyMap_id_eq_cohomologyMapOfSubset]
  exact bijective_restrictMap_of_contractible hc.isClosed_range _ j

end Arc

section Suspension

variable {S T S' T' : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace S']
  [TopologicalSpace T'] {f : C(S, T)} {f' : C(S', T')} {a : C(SegDisk × S, S')}
  {b : C(SegDisk × T, T')} (hf : ∀ d s, f' (a (d, s)) = b (d, f s))

/-- The map `D × (T ∪_f CS) → T' ∪_{f'} CS'` on the slice `{d} × M_f`. -/
def coneSuspensionSlice (d : SegDisk) : C(MappingCylinder f, MapCone f') :=
  MappingCylinder.lift
    ((toMapCone f').comp ((mkCyl f').comp ⟨fun p => (p.1, a (d, p.2)), by fun_prop⟩))
    ((toMapCone f').comp ((mkBase f').comp ⟨fun y => b (d, y), by fun_prop⟩)) fun s =>
      (toMapCone_mkCyl_eq_mkBase_iff f').2 ⟨rfl, hf d s⟩

/-- **The map of mapping cones** `D × (T ∪_f CS) → T' ∪_{f'} CS'`, `(d, [t, s]) ↦ [t, a(d, s)]`,
`(d, y) ↦ b(d, y)`. -/
def coneSuspensionFun (p : SegDisk × MapCone f) : MapCone f' :=
  Quotient.lift (coneSuspensionSlice hf p.1) (fun x y h => by
    rcases h with rfl | ⟨⟨s, rfl⟩, ⟨s', rfl⟩⟩
    · rfl
    · rw [incl_apply, incl_apply, coneSuspensionSlice, lift_mkCyl, lift_mkCyl]
      exact (toMapCone_mkCyl_eq_iff f').2 ⟨rfl, Or.inr (Or.inl rfl)⟩) p.2

theorem coneSuspensionFun_cyl (d : SegDisk) (t : I) (s : S) :
    coneSuspensionFun hf (d, toMapCone f (mkCyl f (t, s))) =
      toMapCone f' (mkCyl f' (t, a (d, s))) :=
  MappingCylinder.lift_mkCyl _ _

theorem coneSuspensionFun_base (d : SegDisk) (y : T) :
    coneSuspensionFun hf (d, toMapCone f (mkBase f y)) = toMapCone f' (mkBase f' (b (d, y))) :=
  MappingCylinder.lift_mkBase _ _

variable [CompactSpace S] [T2Space S] [CompactSpace T] [T2Space T] [CompactSpace S'] [T2Space S']
  [CompactSpace T'] [T2Space T']

theorem continuous_coneSuspensionFun : Continuous (coneSuspensionFun hf) := by
  have : CompactSpace (MappingCylinder f) := MappingCylinder.compactSpace f
  have hq : Continuous (Prod.map id (toMapCone f) : SegDisk × MappingCylinder f → _) :=
    continuous_id.prodMap (toMapCone f).continuous
  rw [(hq.isClosedMap.isQuotientMap hq
    (Function.surjective_id.prodMap (surjective_toMapCone f))).continuous_iff]
  refine MappingCylinder.continuous_prod_iff.2 ⟨?_, ?_⟩
  · have h : Continuous fun q : SegDisk × I × S =>
        toMapCone f' (mkCyl f' (q.2.1, a (q.1, q.2.2))) := by fun_prop
    exact h.congr fun q => (coneSuspensionFun_cyl hf q.1 q.2.1 q.2.2).symm
  · have h : Continuous fun q : SegDisk × T => toMapCone f' (mkBase f' (b (q.1, q.2))) := by
      fun_prop
    exact h.congr fun q => (coneSuspensionFun_base hf q.1 q.2).symm

variable {s₀ : S} {s₀' : S'} {t₀' : T'} (ha : IsSuspension s₀ s₀' a)
  (hb : IsSuspension (f s₀) t₀' b)

include ha hb hf in
omit [CompactSpace S] [T2Space S] [CompactSpace T] [T2Space T] [CompactSpace S'] [T2Space S']
  [CompactSpace T'] [T2Space T'] in
theorem suspension_base : f' s₀' = t₀' := by
  obtain ⟨⟨d, s⟩, h⟩ := ha.surjective s₀'
  have h1 := (ha.eq_base_iff d s).1 h
  rw [← h, hf]
  exact (hb.eq_base_iff _ _).2 (h1.imp id fun h => congrArg f h)

include ha hb in
omit [CompactSpace S] [T2Space S] [CompactSpace T] [T2Space T] [CompactSpace S'] [T2Space S']
  [CompactSpace T'] [T2Space T'] in
theorem surjective_coneSuspensionFun : Function.Surjective (coneSuspensionFun hf) := by
  intro x
  induction x using mapCone_ind with
  | cyl t s' =>
    obtain ⟨⟨d, s⟩, rfl⟩ := ha.surjective s'
    exact ⟨(d, toMapCone f (mkCyl f (t, s))), coneSuspensionFun_cyl hf d t s⟩
  | base y' =>
    obtain ⟨⟨d, y⟩, rfl⟩ := hb.surjective y'
    exact ⟨(d, toMapCone f (mkBase f y)), coneSuspensionFun_base hf d y⟩

include ha hb in
omit [CompactSpace S] [T2Space S] [CompactSpace T] [T2Space T] [CompactSpace S'] [T2Space S']
  [CompactSpace T'] [T2Space T'] in
theorem coneSuspensionFun_preimage : coneSuspensionFun hf ⁻¹' range (coneArcMap f' s₀') =
    segPair (range (coneArcMap f s₀)) := by
  ext ⟨d, x⟩
  change coneSuspensionFun hf (d, x) ∈ range (coneArcMap f' s₀') ↔
    x ∈ range (coneArcMap f s₀) ∨ d ∈ unitDiskBoundary ℝ
  induction x using mapCone_ind with
  | cyl t s =>
    rw [coneSuspensionFun_cyl, mkCyl_mem_arc, mkCyl_mem_arc, ha.eq_base_iff, hf,
      suspension_base hf ha hb, hb.eq_base_iff]
    tauto
  | base y =>
    rw [coneSuspensionFun_base, mkBase_mem_arc, mkBase_mem_arc, suspension_base hf ha hb,
      hb.eq_base_iff]
    tauto

include ha hb in
omit [CompactSpace S] [T2Space S] [CompactSpace T] [T2Space T] [CompactSpace S'] [T2Space S']
  [CompactSpace T'] [T2Space T'] in
theorem injOn_coneSuspensionFun :
    InjOn (coneSuspensionFun hf) (segPair (range (coneArcMap f s₀)))ᶜ := by
  rw [← coneSuspensionFun_preimage hf ha hb]
  have h1 : ∀ {d d' : SegDisk} {y y' : T}, toMapCone f' (mkBase f' (b (d, y))) ∉
      range (coneArcMap f' s₀') → b (d, y) = b (d', y') → d = d' ∧ y = y' := fun h h' => by
    rw [mkBase_mem_arc, suspension_base hf ha hb] at h
    exact Prod.mk.inj (hb.injective h' h)
  rintro ⟨d, x⟩ hx ⟨d', x'⟩ hx' h
  change coneSuspensionFun hf (d, x) ∉ range (coneArcMap f' s₀') at hx
  change coneSuspensionFun hf (d', x') ∉ range (coneArcMap f' s₀') at hx'
  induction x using mapCone_ind with
  | cyl t s =>
    rw [coneSuspensionFun_cyl] at hx h
    induction x' using mapCone_ind with
    | cyl t' s' =>
      rw [coneSuspensionFun_cyl, toMapCone_mkCyl_eq_iff] at h
      obtain ⟨rfl, h⟩ := h
      rw [mkCyl_mem_arc, not_or, not_or] at hx
      rcases h with h | h | ⟨rfl, h⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ha.injective h hx.1)
        rfl
      · exact absurd h hx.2.1
      · rw [hf, hf] at h
        have hy : toMapCone f' (mkBase f' (b (d, f s))) ∉ range (coneArcMap f' s₀') := by
          rw [mkBase_mem_arc, ← hf]
          exact fun h => hx.2.2 ⟨rfl, h⟩
        obtain ⟨rfl, h2⟩ := h1 hy h
        exact Prod.ext rfl ((toMapCone_mkCyl_eq_iff f).2 ⟨rfl, Or.inr (Or.inr ⟨rfl, h2⟩)⟩)
    | base y' =>
      rw [coneSuspensionFun_base] at h hx'
      obtain ⟨rfl, h'⟩ := (toMapCone_mkCyl_eq_mkBase_iff f').1 h
      rw [hf] at h'
      obtain ⟨rfl, h2⟩ := h1 hx' h'.symm
      exact Prod.ext rfl ((toMapCone_mkCyl_eq_mkBase_iff f).2 ⟨rfl, h2.symm⟩)
  | base y =>
    rw [coneSuspensionFun_base] at hx h
    induction x' using mapCone_ind with
    | cyl t' s' =>
      rw [coneSuspensionFun_cyl] at h
      obtain ⟨rfl, h'⟩ := (toMapCone_mkCyl_eq_mkBase_iff f').1 h.symm
      rw [hf] at h'
      obtain ⟨rfl, h2⟩ := h1 hx h'.symm
      exact Prod.ext rfl ((toMapCone_mkCyl_eq_mkBase_iff f).2 ⟨rfl, h2.symm⟩).symm
    | base y' =>
      rw [coneSuspensionFun_base, toMapCone_mkBase_eq_iff] at h
      obtain ⟨rfl, rfl⟩ := h1 hx h
      rfl

include hf ha hb in
/-- **The squares on the mapping cone of a suspension**: let `f' : S' → T'` be the suspension of
`f : S → T`. Then `Sqᵏ` is nonzero on `Ȟⁿ⁺¹` of the mapping cone of `f'` if and only if it is
nonzero on `Ȟⁿ` of the mapping cone of `f`, `n ≥ 1`. -/
theorem sq_mapCone_suspension_ne_zero_iff {k n m : ℕ} (hn : n ≠ 0) (h : k + n = m)
    (h' : k + (n + 1) = m + 1) : sq (∅ : Set (MapCone f')) k (n + 1) (m + 1) h' ≠ 0 ↔
      sq (∅ : Set (MapCone f)) k n m h ≠ 0 := by
  rw [← sq_arc_ne_zero_iff f' s₀' (Nat.succ_ne_zero n) h', ← sq_arc_ne_zero_iff f s₀ hn h,
    ← sq_segment_ne_zero_iff (isClosedEmbedding_coneArcMap f s₀).isClosed_range h h']
  exact (sq_ne_zero_iff_of_bijective (continuous_coneSuspensionFun hf)
    (coneSuspensionFun_preimage hf ha hb).ge h' fun j _ =>
      bijective_cohomologyMap_of_relHomeomorph _ j (continuous_coneSuspensionFun hf)
        (surjective_coneSuspensionFun hf ha hb) (coneSuspensionFun_preimage hf ha hb)
          (injOn_coneSuspensionFun hf ha hb)).symm

end Suspension

end TopComb.Cech
