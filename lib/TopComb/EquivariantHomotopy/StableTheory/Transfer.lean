module

public import TopComb.EquivariantHomotopy.StableTheory.ChangeOfGroups

/-!
# The transfer of an `H`-map to a `G`-map

Let `H` be a subgroup of a finite group `G`, let `S` be a pointed `G`-space, and let `q : S → S` be
a pointed `H`-map which is constant outside a closed set `K` with `g K ∩ K = ∅` for `g ∉ H`
(`TopComb.CollapseMap`). The example is the sphere `S^V` of a representation `V` with a point `v₀`
of isotropy group `H`, where `K` is a small ball about `v₀` and `q` is the map which collapses the
outside of the ball. Then a pointed `H`-map `k : S ∧ Z → B` between pointed `G`-spaces gives the
pointed `G`-map

`tr(k) : S ∧ Z → B`, `v ∧ z ↦ g k(q(g⁻¹v) ∧ g⁻¹z)` for `v ∈ g K`, and `v ∧ z ↦ *` otherwise

(`TopComb.CollapseMap.transfer`). This is the map obtained from `k` by the Pontrjagin–Thom
construction for the orbit `G/H ⊆ V` in T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
pp. 148–149.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type*} [Group G] (H : Subgroup G) {S : Type*} [TopologicalSpace S] [MulAction G S]
  (s₀ : S)

/-- A pointed `H`-map `q : S → S` of a pointed `G`-space `S` which is constant outside a closed set
`K` whose translates `g K`, `g H ∈ G/H`, are pairwise disjoint. -/
structure CollapseMap where
  /-- the pointed `H`-map `q` -/
  map : PointedEquivariantMap H S S s₀ s₀
  /-- the closed set `K` -/
  support : Set S
  isClosed_support : IsClosed support
  map_of_notMem : ∀ s ∉ support, map.1 s = s₀
  mem_of_smul_mem : ∀ (g : G) (s : S), s ∈ support → g • s ∈ support → g ∈ H

namespace CollapseMap

variable {H s₀} (P : CollapseMap H s₀) {hs₀ : ∀ g : G, g • s₀ = s₀} {Z : Type*}
  [TopologicalSpace Z] [MulAction G Z] {z₀ : Z} {hz₀ : ∀ g : G, g • z₀ = z₀} {B : Type*}
  [TopologicalSpace B] [MulAction G B] {b₀ : B}

open Classical in
/-- An element `g` with `s ∈ g K`, if there is one. -/
def index (s : S) : G :=
  if h : ∃ g : G, g⁻¹ • s ∈ P.support then h.choose else 1

theorem index_mem {g : G} {s : S} (h : g⁻¹ • s ∈ P.support) :
    (P.index s)⁻¹ • s ∈ P.support := by
  have h' : ∃ g : G, g⁻¹ • s ∈ P.support := ⟨g, h⟩
  rw [index, dite_eq_left h']
  exact h'.choose_spec

theorem index_inv_mul_mem {g : G} {s : S} (h : g⁻¹ • s ∈ P.support) :
    (P.index s)⁻¹ * g ∈ H :=
  P.mem_of_smul_mem _ _ h (by rw [mul_smul, smul_inv_smul]; exact P.index_mem h)

/-- The function `(v, z) ↦ g k(q(g⁻¹v), g⁻¹z)`. -/
def transferAt (k : S → Z → B) (g : G) (s : S) (z : Z) : B :=
  g • k (P.map.1 (g⁻¹ • s)) (g⁻¹ • z)

/-- The function `tr(k)`. -/
def transferFun (k : S → Z → B) (s : S) (z : Z) : B :=
  P.transferAt k (P.index s) s z

variable {k : S → Z → B}

omit [TopologicalSpace Z] [TopologicalSpace B] in
theorem transferAt_mul (hk : ∀ (h : H) s z, k (h • s) (h • z) = h • k s z) (g : G) (h : H) (s : S)
    (z : Z) : P.transferAt k (g * h) s z = P.transferAt k g s z := by
  have h2 : P.map.1 ((h : G)⁻¹ • g⁻¹ • s) = h⁻¹ • P.map.1 (g⁻¹ • s) :=
    P.map.1.map_smul h⁻¹ (g⁻¹ • s)
  rw [transferAt, transferAt, mul_inv_rev, mul_smul, mul_smul, mul_smul, h2]
  exact congrArg (g • ·) ((hk h _ _).symm.trans
    (congrArg₂ k (smul_inv_smul h _) (smul_inv_smul (h : G) _)))

omit [TopologicalSpace Z] [TopologicalSpace B] in
theorem transferAt_of_notMem (hb₀ : ∀ g : G, g • b₀ = b₀) (hk₀ : ∀ z, k s₀ z = b₀) {g : G} {s : S}
    (h : g⁻¹ • s ∉ P.support) (z : Z) : P.transferAt k g s z = b₀ := by
  rw [transferAt, P.map_of_notMem _ h, hk₀, hb₀]

omit [TopologicalSpace Z] [TopologicalSpace B] in
/-- On the complement of the sets `g' K` with `g' ∉ g H` the function `tr(k)` is
`(v, z) ↦ g k(q(g⁻¹v), g⁻¹z)`. -/
theorem transferFun_eq (hb₀ : ∀ g : G, g • b₀ = b₀) (hk₀ : ∀ z, k s₀ z = b₀)
    (hk : ∀ (h : H) s z, k (h • s) (h • z) = h • k s z) {g : G} {s : S}
    (h : ∀ g' : G, g'⁻¹ • s ∈ P.support → g⁻¹ * g' ∈ H) (z : Z) :
    P.transferFun k s z = P.transferAt k g s z := by
  by_cases hs : ∃ g' : G, g'⁻¹ • s ∈ P.support
  · obtain ⟨g', hg'⟩ := hs
    have h1 := h _ (P.index_mem hg')
    refine Eq.trans ?_ (P.transferAt_mul hk g ⟨_, h1⟩ s z)
    exact congrArg (P.transferAt k · s z) (mul_inv_cancel_left g (P.index s)).symm
  · exact (P.transferAt_of_notMem hb₀ hk₀ (fun h ↦ hs ⟨_, h⟩) z).trans
      (P.transferAt_of_notMem hb₀ hk₀ (fun h ↦ hs ⟨_, h⟩) z).symm

omit [TopologicalSpace Z] [TopologicalSpace B] in
theorem transferFun_smul (hb₀ : ∀ g : G, g • b₀ = b₀) (hk₀ : ∀ z, k s₀ z = b₀)
    (hk : ∀ (h : H) s z, k (h • s) (h • z) = h • k s z) (a : G) (s : S) (z : Z) :
    P.transferFun k (a • s) (a • z) = a • P.transferFun k s z := by
  refine (P.transferFun_eq hb₀ hk₀ hk (g := a * P.index s) (fun g' h ↦ ?_) (a • z)).trans ?_
  · have h1 := P.index_inv_mul_mem (g := a⁻¹ * g') (s := s) (by
      rwa [mul_inv_rev, inv_inv, mul_smul])
    rwa [mul_inv_rev, mul_assoc]
  · rw [transferFun, transferAt, transferAt, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul,
      mul_smul, inv_smul_smul]

omit [TopologicalSpace Z] [TopologicalSpace B] in
theorem transferFun_left (hb₀ : ∀ g : G, g • b₀ = b₀) (hs₀ : ∀ g : G, g • s₀ = s₀)
    (hk₀ : ∀ z, k s₀ z = b₀) (z : Z) : P.transferFun k s₀ z = b₀ := by
  rw [transferFun, transferAt, hs₀, P.map.2, hk₀, hb₀]

omit [TopologicalSpace Z] [TopologicalSpace B] in
theorem transferFun_right (hb₀ : ∀ g : G, g • b₀ = b₀) (hz₀ : ∀ g : G, g • z₀ = z₀)
    (hk₀ : ∀ s, k s z₀ = b₀) (s : S) : P.transferFun k s z₀ = b₀ := by
  rw [transferFun, transferAt, hz₀, hk₀, hb₀]

/-- The transfers of a continuous family of `H`-maps form a continuous family. -/
theorem continuous_transferFun [Finite G] [ContinuousConstSMul G S] [ContinuousConstSMul G Z]
    [ContinuousConstSMul G B] {T : Type*} [TopologicalSpace T] (hb₀ : ∀ g : G, g • b₀ = b₀)
    {k : T → S → Z → B} (hk₀ : ∀ t z, k t s₀ z = b₀)
    (hk : ∀ t (h : H) s z, k t (h • s) (h • z) = h • k t s z)
    (hc : Continuous fun p : T × (S × Z) ↦ k p.1 p.2.1 p.2.2) :
    Continuous fun p : T × (S × Z) ↦ P.transferFun (k p.1) p.2.1 p.2.2 := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  have hF : Continuous fun q : T × (S × Z) ↦ P.transferAt (k q.1) (P.index p.2.1) q.2.1 q.2.2 := by
    refine (hc.comp (continuous_fst.prodMk ((P.map.1.continuous.comp ((continuous_const_smul
      (P.index p.2.1)⁻¹).comp (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_const_smul (P.index p.2.1)⁻¹).comp
          (continuous_snd.comp continuous_snd))))).const_smul (P.index p.2.1)
  refine hF.continuousAt.congr ?_
  have hU : IsOpen {s : S | ∀ g' : G, (P.index p.2.1)⁻¹ * g' ∉ H → g'⁻¹ • s ∉ P.support} := by
    have h1 : {s : S | ∀ g' : G, (P.index p.2.1)⁻¹ * g' ∉ H → g'⁻¹ • s ∉ P.support} =
        ⋂ g' : G, {s | (P.index p.2.1)⁻¹ * g' ∉ H → g'⁻¹ • s ∉ P.support} := by
      ext s
      simp only [mem_iInter]
      rfl
    rw [h1]
    refine isOpen_iInter_of_finite fun g' ↦ ?_
    by_cases hg : (P.index p.2.1)⁻¹ * g' ∈ H
    · simp only [hg, not_true_eq_false, false_implies]
      exact isOpen_univ
    · convert P.isClosed_support.isOpen_compl.preimage (continuous_const_smul g'⁻¹) using 1
      exact Set.ext fun s ↦ ⟨fun h ↦ h hg, fun h _ ↦ h⟩
  have hp : p.2.1 ∈ {s : S | ∀ g' : G, (P.index p.2.1)⁻¹ * g' ∉ H → g'⁻¹ • s ∉ P.support} :=
    fun g' hg h ↦ hg (P.index_inv_mul_mem h)
  filter_upwards [(hU.preimage (continuous_fst.comp continuous_snd)).mem_nhds hp] with q hq
  exact (P.transferFun_eq hb₀ (hk₀ q.1) (hk q.1) (fun g' h ↦ by_contra fun h' ↦ hq g' h' h) _).symm

section Map

variable (hs₀ hz₀) [Finite G] [ContinuousConstSMul G S] [ContinuousConstSMul G Z]
  [ContinuousConstSMul G B]
  (hb₀ : ∀ g : G, g • b₀ = b₀)

/-- **The transfer** `tr(k) : S ∧ Z → B` of a pointed `H`-map `k : S ∧ Z → B`. -/
def transfer (k : PointedEquivariantMap H (Smash (resFix H hs₀) (resFix H hz₀)) B Smash.base b₀) :
    PointedEquivariantMap G (Smash hs₀ hz₀) B Smash.base b₀ :=
  Smash.desc hs₀ hz₀ hb₀ (P.transferFun fun s z ↦ k.1 (Smash.mk s z))
    ((P.continuous_transferFun (T := Unit) (k := fun _ s z ↦ k.1 (Smash.mk s z)) hb₀
      (fun _ ↦ Smash.map_mk_left k) (fun _ h s z ↦ k.1.map_smul h (Smash.mk s z))
          ((Smash.continuous_map_mk k).comp continuous_snd)).comp
        ((continuous_const (y := ())).prodMk continuous_id))
    (P.transferFun_smul hb₀ (Smash.map_mk_left k) fun h s z ↦ k.1.map_smul h (Smash.mk s z))
    (P.transferFun_left hb₀ hs₀ (Smash.map_mk_left k))
    (P.transferFun_right hb₀ hz₀ (Smash.map_mk_right k))

variable (k k' : PointedEquivariantMap H (Smash (resFix H hs₀) (resFix H hz₀)) B Smash.base b₀)

theorem transfer_mk (s : S) (z : Z) :
    (P.transfer hs₀ hz₀ hb₀ k).1 (Smash.mk s z) = P.transferAt (fun s z ↦ k.1 (Smash.mk s z))
        (P.index s) s z := rfl

/-- `tr(k)(v ∧ z) = g k(q(g⁻¹v) ∧ g⁻¹z)` for `v ∈ g K`. -/
theorem transfer_mk_of_mem (s : S) (z : Z) {g : G} (h : g⁻¹ • s ∈ P.support) :
    (P.transfer hs₀ hz₀ hb₀ k).1 (Smash.mk s z) =
      g • k.1 (Smash.mk (P.map.1 (g⁻¹ • s)) (g⁻¹ • z)) := by
  refine P.transferFun_eq (k := fun s z ↦ k.1 (Smash.mk s z)) hb₀ (Smash.map_mk_left k)
      (fun h s z ↦ k.1.map_smul h (Smash.mk s z))
    (fun g' h' ↦ ?_) z
  have h1 := H.mul_mem (H.inv_mem (P.index_inv_mul_mem h)) (P.index_inv_mul_mem h')
  rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h1

/-- `tr(k)(v ∧ z) = *` if `v` is in no set `g K`. -/
theorem transfer_mk_of_forall_notMem (s : S) (z : Z) (h : ∀ g : G, g⁻¹ • s ∉ P.support) :
    (P.transfer hs₀ hz₀ hb₀ k).1 (Smash.mk s z) = b₀ :=
  P.transferAt_of_notMem (k := fun s z ↦ k.1 (Smash.mk s z)) hb₀
    (Smash.map_mk_left k) (h _) z

variable {k k'} in
theorem transfer_homotopic (h : PointedEquivariantHomotopic k k') :
    PointedEquivariantHomotopic (P.transfer hs₀ hz₀ hb₀ k) (P.transfer hs₀ hz₀ hb₀ k') := by
  obtain ⟨K, hK⟩ := h
  have h1 : ∀ t z, K (t, Smash.mk s₀ z) = b₀ := fun t z ↦
    (congrArg (fun w ↦ K (t, w)) (Smash.mk_left z)).trans (hK t)
  have h2 : ∀ t s, K (t, Smash.mk s z₀) = b₀ := fun t s ↦
    (congrArg (fun w ↦ K (t, w)) (Smash.mk_right s)).trans (hK t)
  refine Smash.homotopic_of hb₀ (fun t ↦ P.transferFun fun s z ↦ K (t, Smash.mk s z))
    (P.continuous_transferFun (k := fun t s z ↦ K (t, Smash.mk s z)) hb₀ h1
        (fun t h s z ↦ K.map_smul t h (Smash.mk s z))
      (K.continuous.comp (continuous_fst.prodMk (Collapse.continuous_mk.comp continuous_snd))))
    (fun g t ↦ P.transferFun_smul hb₀ (h1 t) (fun h s z ↦ K.map_smul t h (Smash.mk s z)) g)
    (fun t ↦ P.transferFun_left hb₀ hs₀ (h1 t)) (fun t ↦ P.transferFun_right hb₀ hz₀ (h2 t))
    (fun s z ↦ ?_) fun s z ↦ ?_
  · exact congrArg (P.index s • ·) (K.apply_zero _)
  · exact congrArg (P.index s • ·) (K.apply_one _)

/-- The composition of `tr(k)` with an `H`-map `r` which sends the points `g k(w)`, `g ∉ H`, to the
base point is `r k (q ∧ id)`. -/
theorem comp_transfer_mk {D : Type*} {d₀ : D} (r : B → D) (hr₀ : r b₀ = d₀)
    (hr : ∀ g ∉ H, ∀ w, r (g • k.1 w) = d₀) (s : S) (z : Z) :
    r ((P.transfer hs₀ hz₀ hb₀ k).1 (Smash.mk s z)) = r (k.1 (Smash.mk (P.map.1 s) z)) := by
  by_cases h : P.index s ∈ H
  · refine congrArg r ((P.transfer_mk hs₀ hz₀ hb₀ k s z).trans ?_)
    refine Eq.trans ?_ ((P.transferAt_mul
      (k := fun s z ↦ k.1 (Smash.mk s z)) (fun h s z ↦ k.1.map_smul h (Smash.mk s z)) 1 ⟨_, h⟩ s
          z).trans ?_)
    · exact congrArg (P.transferAt (fun s z ↦ k.1 (Smash.mk s z)) · s z) (one_mul _).symm
    · rw [transferAt, inv_one, one_smul, one_smul, one_smul]
  · have h1 : s ∉ P.support := fun hs ↦ h (by
      have := P.index_inv_mul_mem (g := 1) (s := s) (by rwa [inv_one, one_smul])
      rw [mul_one] at this
      exact inv_mem_iff.1 this)
    rw [P.map_of_notMem s h1, Smash.mk_left, k.2, hr₀]
    exact hr _ h _

/-- If `k(w ∧ g z) = *` for `g ∉ H`, then `tr(k)(v ∧ z) = k(q(v) ∧ z)`. -/
theorem transfer_mk_of_forall (z : Z) (hz : ∀ g ∉ H, ∀ s, k.1 (Smash.mk s (g • z)) = b₀) (s : S) :
    (P.transfer hs₀ hz₀ hb₀ k).1 (Smash.mk s z) = k.1 (Smash.mk (P.map.1 s) z) := by
  by_cases h : P.index s ∈ H
  · refine (P.transfer_mk hs₀ hz₀ hb₀ k s z).trans ?_
    refine Eq.trans ?_ ((P.transferAt_mul
      (k := fun s z ↦ k.1 (Smash.mk s z)) (fun h s z ↦ k.1.map_smul h (Smash.mk s z)) 1 ⟨_, h⟩ s
          z).trans ?_)
    · exact congrArg (P.transferAt (fun s z ↦ k.1 (Smash.mk s z)) · s z) (one_mul _).symm
    · rw [transferAt, inv_one, one_smul, one_smul, one_smul]
  · have h1 : s ∉ P.support := fun hs ↦ h (by
      have := P.index_inv_mul_mem (g := 1) (s := s) (by rwa [inv_one, one_smul])
      rw [mul_one] at this
      exact inv_mem_iff.1 this)
    rw [P.map_of_notMem s h1, Smash.mk_left, k.2, P.transfer_mk hs₀ hz₀, transferAt,
      hz _ (fun h' ↦ h (inv_mem_iff.1 h')), hb₀]

/-- The transfer is natural in `Z`: `tr(k (id ∧ F)) = tr(k) (id ∧ F)` for a `G`-map `F`. -/
theorem transfer_comp_smashMap {Z' : Type*} [TopologicalSpace Z'] [MulAction G Z']
    [ContinuousConstSMul G Z'] {z₀' : Z'} (hz₀' : ∀ g : G, g • z₀' = z₀')
    (F : PointedEquivariantMap G Z' Z z₀' z₀) :
    P.transfer hs₀ hz₀' hb₀ (k.comp (smashMap (resFix H hs₀) (resFix H hz₀') (resFix H hz₀)
        (F.res H))) =
      (P.transfer hs₀ hz₀ hb₀ k).comp (smashMap hs₀ hz₀' hz₀ F) := by
  refine Smash.map_ext fun s z ↦ ?_
  change P.index s • k.1 (Smash.mk _ (F.1 ((P.index s)⁻¹ • z))) =
    P.index s • k.1 (Smash.mk _ ((P.index s)⁻¹ • F.1 z))
  rw [F.1.map_smul]

end Map

end CollapseMap

end TopComb
