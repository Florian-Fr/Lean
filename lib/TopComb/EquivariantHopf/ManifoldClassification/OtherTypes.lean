module

public import TopComb.Index.OrbitDegree.TypeSum
public import TopComb.EquivariantHopf.ExtensionClasses.RelativeGluing
public import TopComb.GCW.RelSubcomplex

/-!
# The points whose orbit types do not occur outside a closed invariant set

Let a finite group `G` act locally linearly on a space `M`, let `A` be a closed invariant subset,
and let the fixed sets `M^H` be connected for the isotropy groups `H` of the points outside `A`. The
points whose orbit type does not occur outside `A` form a subset of `A`, which is again closed. It
is a union of open cells for each equivariant cell structure of `M`, and so it is a subcomplex. The
set `A` itself need not be a subcomplex.

* `TopComb.otherTypes`: the set; `TopComb.isotropyTypesOff_otherTypes`: the isotropy groups outside
  this set are those outside `A`.
* `TopComb.isClosed_otherTypes`: the set is closed. If the points with isotropy group `L` accumulate
  at a point of `M^H`, `L ≤ H`, they accumulate at all points of the connected set `M^H`.
* `TopComb.isSubcomplex_otherTypes`: the set is a subcomplex.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti

namespace TopComb

open OrbitDegree

section Definition

variable {G M : Type} [Group G] [MulAction G M]

variable (G) in
/-- The points of `M` whose orbit type does not occur outside `A`. -/
def otherTypes (A : Set M) : Set M := {x | ∀ y ∉ A, orbitTypeOf G y ≠ orbitTypeOf G x}

theorem otherTypes_subset (A : Set M) : otherTypes G A ⊆ A := fun x hx => by
  by_contra h
  exact hx x h rfl

theorem smul_mem_otherTypes (A : Set M) (g : G) {x : M} (hx : x ∈ otherTypes G A) :
    g • x ∈ otherTypes G A := fun y hy h => hx y hy (h.trans (orbitTypeOf_smul _ g x))

/-- A point which is not in `otherTypes G A` has the isotropy group of a point outside `A`. -/
theorem exists_stabilizer_eq_of_notMem {A : Set M} (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) {x : M}
    (hx : x ∉ otherTypes G A) : ∃ y ∉ A, stabilizer G y = stabilizer G x := by
  simp only [otherTypes, mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨y, hy, h⟩ := hx
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp h
  exact ⟨g • y, fun h' => hy (by simpa using hA g⁻¹ _ h'),
    (stabilizer_smul_eq_stabilizer_map_conj g y).trans hg⟩

/-- The isotropy groups outside `otherTypes G A` are those outside `A`. -/
theorem isotropyTypesOff_otherTypes {A : Set M} (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) :
    isotropyTypesOff G (otherTypes G A) = isotropyTypesOff G A := by
  ext H
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact exists_stabilizer_eq_of_notMem hA hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, fun h => hx (otherTypes_subset A h), rfl⟩

/-- A point of `otherTypes G A` which is fixed by an isotropy group `H` of a point outside `A` has
an isotropy group larger than `H`. -/
theorem otherTypes_inter_subset {A : Set M} {H : Subgroup G} (hH : H ∈ isotropyTypesOff G A) :
    otherTypes G A ∩ fixedPoints H M ⊆ fixedAbove H M := by
  rintro x ⟨hx, hxH⟩
  refine ⟨hxH, fun h => ?_⟩
  obtain ⟨y, hy, hyH⟩ := hH
  exact hx y hy (congrArg OrbitType.mk (hyH.trans h.symm))

end Definition

section Closed

variable {G M : Type} [Group G] [Finite G] [TopologicalSpace M] [MulAction G M]
  {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

omit [Finite G] in
/-- The isotropy group of a point of a linear tube. -/
theorem OrbitDegree.LinearTube.IsTube.mem_stabilizer_apply_iff {K : Subgroup G} {a : M}
    {τ : LinearTube M T K a} (hτ : τ.IsTube) (t : T) (g : G) :
    g ∈ stabilizer G (τ.e t) ↔ ∃ h : g ∈ K, τ.rep ⟨g, h⟩ t = t := by
  constructor
  · intro hg
    have h := hτ g t t hg
    exact ⟨h, τ.isOpenEmbedding.injective ((τ.apply_smul ⟨g, h⟩ t).trans hg)⟩
  · rintro ⟨h, ht⟩
    exact (τ.apply_smul ⟨g, h⟩ t).symm.trans (congrArg τ.e ht)

/-- If there is a point with isotropy group `L` in a linear tube, the points with isotropy group `L`
accumulate at all points of the tube which are fixed by `L`. -/
theorem OrbitDegree.LinearTube.IsTube.mem_closure_stabilizer {K L : Subgroup G} {a : M}
    {τ : LinearTube M T K a} (hτ : τ.IsTube) {t₀ : T} (h₀ : stabilizer G (τ.e t₀) = L) {t : T}
    (ht : ∀ g ∈ L, g • τ.e t = τ.e t) : τ.e t ∈ closure {y : M | stabilizer G y = L} := by
  -- on the ray from `t` in the direction of `t₀` all but finitely many points have the group `L`
  let S : Set ℝ := {c | c ≠ 0 ∧ stabilizer G (τ.e (t + c • t₀)) ≠ L}
  have hS : S.Finite := by
    have h₁ : S ⊆ ⋃ k : K, {c : ℝ | τ.rep k t₀ ≠ t₀ ∧ τ.rep k (t + c • t₀) = t + c • t₀} := by
      rintro c ⟨hc, h⟩
      have hle : L ≤ stabilizer G (τ.e (t + c • t₀)) := fun g hg => by
        obtain ⟨hk, h₂⟩ := (hτ.mem_stabilizer_apply_iff t₀ g).mp (h₀.ge hg)
        obtain ⟨_, h₃⟩ := (hτ.mem_stabilizer_apply_iff t g).mp (ht g hg)
        refine (hτ.mem_stabilizer_apply_iff _ g).mpr ⟨hk, ?_⟩
        rw [map_add, map_smul, h₂, h₃]
      obtain ⟨g, hg, hgL⟩ := IsConcreteLE.not_le_iff_exists.mp fun h' => h (h'.antisymm hle)
      obtain ⟨hk, h₂⟩ := (hτ.mem_stabilizer_apply_iff _ g).mp hg
      exact mem_iUnion.mpr ⟨⟨g, hk⟩, fun h₃ =>
        hgL (h₀.le ((hτ.mem_stabilizer_apply_iff _ g).mpr ⟨hk, h₃⟩)), h₂⟩
    refine (finite_iUnion fun k => Set.Subsingleton.finite ?_).subset h₁
    rintro c ⟨hk, hc⟩ c' ⟨-, hc'⟩
    rw [map_add, map_smul] at hc hc'
    have h₂ : (c - c') • (τ.rep k t₀ - t₀) = 0 := by
      have h₃ : τ.rep k t + c • τ.rep k t₀ - (τ.rep k t + c' • τ.rep k t₀) =
        t + c • t₀ - (t + c' • t₀) := by rw [hc, hc']
      rw [smul_sub, sub_smul, sub_smul, ← sub_eq_zero.mpr h₃]
      abel
    exact sub_eq_zero.mp ((smul_eq_zero.mp h₂).resolve_right (sub_ne_zero.mpr hk))
  have h₁ : Filter.Tendsto (fun c : ℝ => τ.e (t + c • t₀)) (𝓝[≠] 0) (𝓝 (τ.e t)) := by
    have h₂ : Continuous fun c : ℝ => τ.e (t + c • t₀) := by fun_prop
    have h₃ := h₂.tendsto 0
    rw [zero_smul, add_zero] at h₃
    exact h₃.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h₁ ?_
  have h₂ : Sᶜ ∈ 𝓝 (0 : ℝ) := hS.isClosed.isOpen_compl.mem_nhds fun h => h.1 rfl
  filter_upwards [nhdsWithin_le_nhds h₂, self_mem_nhdsWithin] with c hc hc0
  by_contra h
  exact hc ⟨hc0, h⟩

/-- If the points with isotropy group `L ≤ H` accumulate at one point of a connected fixed set
`M^H`, they accumulate at all points of `M^H`. -/
theorem fixedPoints_subset_closure_stabilizer (hM : IsLocallyLinear G M) {H L : Subgroup G}
    (hLH : L ≤ H) (hH : IsPreconnected (fixedSubMulAction H M : Set M)) {x : M}
    (hx : x ∈ fixedSubMulAction H M) (hxL : x ∈ closure {y : M | stabilizer G y = L}) :
    (fixedSubMulAction H M : Set M) ⊆ closure {y : M | stabilizer G y = L} := by
  have : PreconnectedSpace (fixedSubMulAction H M) := isPreconnected_iff_preconnectedSpace.mp hH
  let Q : Set (fixedSubMulAction H M) := (↑) ⁻¹' closure {y : M | stabilizer G y = L}
  have hQ : IsClopen Q := by
    refine ⟨isClosed_closure.preimage continuous_subtype_val, isOpen_iff_mem_nhds.mpr ?_⟩
    intro z hz
    obtain ⟨T, _, _, _, τ, hτ⟩ := hM (z : M)
    have hr : range τ.e ∈ 𝓝 (z : M) :=
      τ.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, τ.apply_zero⟩
    obtain ⟨_, ⟨t₀, rfl⟩, h₀⟩ := mem_closure_iff_nhds.mp hz _ hr
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hr]
    rintro w ⟨t, ht⟩
    change (w : M) ∈ closure _
    rw [← ht]
    exact hτ.mem_closure_stabilizer h₀ fun g hg => ht ▸ w.2 g (hLH hg)
  intro y hy
  exact (hQ.eq_univ ⟨⟨x, hx⟩, hxL⟩).ge (mem_univ (⟨y, hy⟩ : fixedSubMulAction H M))

/-- **The points whose orbit type does not occur outside `A` form a closed set**, for a locally
linear action of a finite group, a closed invariant set `A`, and connected fixed sets `M^H` for the
isotropy groups `H` of the points outside `A`. -/
theorem isClosed_otherTypes (hM : IsLocallyLinear G M) {A : Set M} (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hconn : ∀ H ∈ isotropyTypesOff G A, IsPreconnected (fixedSubMulAction H M : Set M)) :
    IsClosed (otherTypes G A) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  by_contra hx'
  obtain ⟨y, hy, hyx⟩ := exists_stabilizer_eq_of_notMem hA hx'
  obtain ⟨T, _, _, _, τ, hτ⟩ := hM x
  obtain ⟨_, ⟨t₀, rfl⟩, h₀⟩ := mem_closure_iff_nhds.mp hx _
    (τ.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, τ.apply_zero⟩)
  have hL : stabilizer G (τ.e t₀) ≤ stabilizer G x := fun g hg =>
    ((hτ.mem_stabilizer_apply_iff t₀ g).mp hg).1
  have h₁ : x ∈ closure {y : M | stabilizer G y = stabilizer G (τ.e t₀)} := by
    have := hτ.mem_closure_stabilizer (t₀ := t₀) rfl (t := 0) fun g hg => by
      rw [τ.apply_zero]
      exact hL hg
    rwa [τ.apply_zero] at this
  have h₂ : closure {y : M | stabilizer G y = stabilizer G (τ.e t₀)} ⊆ A := by
    refine closure_minimal (fun z hz => ?_) hAc
    by_contra h
    exact h₀ z h (congrArg OrbitType.mk hz)
  exact hy (h₂ (fixedPoints_subset_closure_stabilizer hM hL (hconn _ ⟨y, hy, hyx⟩)
    (fun g hg => hg) h₁ fun g hg => hyx.ge hg))

end Closed

section Subcomplex

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- The interior of the cube is dense. -/
theorem CubeDisk.mem_closure_interior {n : ℕ} (z : CubeDisk n) :
    z ∈ closure {y : CubeDisk n | ‖(y : Fin n → ℝ)‖ < 1} := by
  have hz : ‖(z : Fin n → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  let c (t : ℝ) : ℝ := max 0 (min 1 t)
  have hc0 (t) : 0 ≤ c t := le_max_left _ _
  have hc1 (t) : c t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  let γ (t : ℝ) : CubeDisk n := ⟨c t • (z : Fin n → ℝ), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (hc0 t)]
    exact (mul_le_of_le_one_right (hc0 t) hz).trans (hc1 t))⟩
  have hγ : Continuous γ := by fun_prop
  have h₁ : Filter.Tendsto γ (𝓝[<] 1) (𝓝 z) := by
    have h := hγ.tendsto 1
    rw [show γ 1 = z from Subtype.ext (by simp [γ, c])] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h₁ ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h₂ : c t < 1 := max_lt zero_lt_one ((min_le_right _ _).trans_lt ht)
  change ‖c t • (z : Fin n → ℝ)‖ < 1
  rw [norm_smul, Real.norm_of_nonneg (hc0 t)]
  exact (mul_le_of_le_one_right (hc0 t) hz).trans_lt h₂

/-- **The points whose orbit type does not occur outside `A` form a subcomplex** of each
`G`-complex, if they form a closed set. -/
theorem isSubcomplex_otherTypes (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) {A : Set X}
    (h : IsClosed (otherTypes G A)) : K.IsSubcomplex (otherTypes G A) ∅ where
  subset := subset_univ _
  inter_base := inter_empty _
  isClosed_base := isClosed_empty
  smul_mem g _ hx := smul_mem_otherTypes A g hx
  closedCell_subset n j hj := by
    have hs (g : G) {z : CubeDisk n} (hz : ‖(z : Fin n → ℝ)‖ < 1) :
        orbitTypeOf G (g • K.charMap n j z) = OrbitType.mk (K.isotropy n j) := by
      rw [orbitTypeOf_smul]
      refine congrArg OrbitType.mk (le_antisymm (fun l hl => ?_) fun l hl =>
        (K.cells n).smul_charMap j l hl z)
      have h₁ : (1 : G) • (K.cells n).charMap j z = l • (K.cells n).charMap j z :=
        (one_smul _ _).trans (mem_stabilizer_iff.mp hl).symm
      simpa using ((K.cells n).injective hz hz h₁).2.2
    obtain ⟨_, ⟨g₀, z₀, hz₀, rfl⟩, h₀⟩ := hj
    rintro _ ⟨⟨g, z⟩, rfl⟩
    have hc : IsClosed {z : CubeDisk n | g • K.charMap n j z ∈ otherTypes G A} :=
      h.preimage ((K.charMap n j).continuous.const_smul g)
    have h₂ : {z : CubeDisk n | ‖(z : Fin n → ℝ)‖ < 1} ⊆
        {z : CubeDisk n | g • K.charMap n j z ∈ otherTypes G A} := fun z hz y hy h' =>
      h₀ y hy (h'.trans ((hs g hz).trans (hs g₀ hz₀).symm))
    exact closure_minimal h₂ hc (CubeDisk.mem_closure_interior z)

end Subcomplex

end TopComb
