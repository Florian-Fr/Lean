module

public import TopComb.EquivariantTriangulation.Straighten
public import TopComb.EquivariantTriangulation.Attach
public import TopComb.EquivariantTriangulation.Charts
public import TopComb.EquivariantTriangulation.InvariantPolyhedron

@[expose] public section

/-!
# Equivariant triangulations of closed smooth manifolds with a finite group action

Let a finite group `G` act smoothly on a closed smooth manifold `X`, let `f : X → ℝ` be a smooth
invariant function and `a` a regular value of `f`.

* `exists_equivariant_polyhedron`: there are a `G`-invariant compact polyhedron `P` in a permutation
  module `G → Fin m → ℝ` and an equivariant homeomorphism from `P` to `X` such that the points with
  `f ≤ a` form a subpolyhedron.
* `exists_equivariant_triangulation`: the polyhedron has a finite triangulation that is
  invariant under `G`, in which the points with `f ≤ a` form a subcomplex, and in which a vertex
  and its image under a group element lie in a common simplex only if they are equal.
* `exists_equivariant_triangulation_closed`: the case without a function.
* `exists_equivariant_triangulation_sublevel`: the sublevel `{f ≤ a}` has a finite equivariant
  triangulation.

For the trivial group this is the theorem of S. S. Cairns (*On the triangulation of regular loci*,
Ann. of Math. 35 (1934)) and J. H. C. Whitehead (*On C¹-complexes*, Ann. of Math. 41 (1940)). For
finite groups it is the theorem of S. Illman (*Smooth equivariant triangulations of `G`-manifolds
for `G` a finite group*, Ann. Acad. Sci. Fenn. 4 (1978)), here for closed manifolds and as a
homeomorphism. The proof is Whitehead's: the polyhedron is built by attaching polytopes of finitely
many equivariant charts one after another, after a small change of the map constructed so far.
-/

open Set Metric Geometry TauCeti Module Filter Topology
open scoped Manifold ContDiff

namespace TopComb.EquivariantTriangulation

variable {G E X : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]

/-! ### Change of the coordinate space and of the function -/

/-- A model can be transported along a linear isomorphism of the coordinate spaces. -/
theorem IsModel.transport {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    {f : X → ℝ} {P : Set (G → W)} {T : (G → W) → X} (hM : IsModel E f P T) (L : W ≃L[ℝ] W') :
    ∃ (P' : Set (G → W')) (T' : (G → W') → X), IsModel E f P' T' ∧ T' '' P' = T '' P := by
  let A : (G → W) →L[ℝ] (G → W') := ContinuousLinearMap.pi fun g =>
    (L : W →L[ℝ] W').comp (ContinuousLinearMap.proj g)
  let B : (G → W') →L[ℝ] (G → W) := ContinuousLinearMap.pi fun g =>
    (L.symm : W' →L[ℝ] W).comp (ContinuousLinearMap.proj g)
  have hBA : ∀ x, B (A x) = x := fun x => by ext g; simp [A, B]
  have hBs : ∀ g x, B (shift g x) = shift g (B x) := fun g x => by ext a; simp [B]
  have hAs : ∀ g x, A (shift g x) = shift g (A x) := fun g x => by ext a; simp [A]
  have hBP : MapsTo B (A '' P) P := by rintro _ ⟨x, hx, rfl⟩; rwa [hBA]
  have hP' : IsCompactPolyhedron (A '' P) := hM.poly.image (MW.LinearFrame.Cap.isPLOn_clm A P)
  have hB := MW.LinearFrame.Cap.isPLOn_clm B (A '' P)
  refine ⟨A '' P, T ∘ B, ⟨hP', ?_, ?_, fun θ hθ => ?_, ?_, ?_⟩, ?_⟩
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨shift g x, hM.shift_mem g x hx, hAs g x⟩
  · rintro g _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, hBs, hBA, hM.map_shift g x hx]
  · exact (hM.limit θ hθ).comp_isPLOn hP' hB hBP
  · obtain ⟨l, hl, hd⟩ := hM.anti
    set C : ℝ := ‖A‖ + 1
    have hC : 0 < C := by positivity
    refine ⟨l.map fun θ z => C * θ z, fun θ hθ => ?_, ?_⟩
    · obtain ⟨η, hη, rfl⟩ := List.mem_map.1 hθ
      exact contMDiff_const.mul (hl η hη)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [Function.comp_apply, hBA]
      have h1 : gauge (l.map fun θ z => C * θ z) (T x) (T y) = C * gauge l (T x) (T y) := by
        clear hd hl
        induction l with
        | nil => simp
        | cons θ l ih =>
          simp only [List.map_cons, gauge_cons, ih, mul_add, ← mul_sub, abs_mul, abs_of_pos hC]
      rw [h1, ← map_sub]
      refine (A.le_opNorm _).trans ?_
      gcongr
      · exact (lt_add_one _).le
      · exact hd x hx y hy
  · exact hM.height.comp hB hBP
  · rw [← image_comp]
    exact image_congr fun x _ => congrArg T (hBA x)

variable (G E) in
/-- The compact set `A` lies in the interior of the image of a polyhedral model. -/
def IsCovered (f : X → ℝ) (A : Set X) : Prop :=
  ∃ (m : ℕ) (P : Set (G → Fin m → ℝ)) (T : (G → Fin m → ℝ) → X),
    IsModel E f P T ∧ A ⊆ interior (T '' P)

theorem isCovered_empty [Nonempty X] (f : X → ℝ) : IsCovered G E f ∅ :=
  ⟨0, ∅, fun _ => Classical.arbitrary X, isModel_empty _ _, empty_subset _⟩

/-- The function can be composed with a PL function. -/
theorem IsCovered.comp {f : X → ℝ} {A : Set X} (h : IsCovered G E f A) {ψ : ℝ → ℝ}
    (hψ : TauCeti.IsPLOn ψ univ) : IsCovered G E (ψ ∘ f) A := by
  obtain ⟨m, P, T, hM, hA⟩ := h
  exact ⟨m, P, T, ⟨hM.poly, hM.shift_mem, hM.map_shift, hM.limit, hM.anti,
    hψ.comp hM.height fun _ _ => mem_univ _⟩, hA⟩

variable [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **One step**: a compact set that is covered by a model can be enlarged by the translates of a
compact set in the interior of the polytope of a slice datum. -/
theorem IsCovered.union_slice (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z)
    {f : X → ℝ} (hf : ∀ (g : G) (z : X), f (g • z) = f z) {A : Set X} (hA : IsCompact A)
    (h : IsCovered G E f A) (S : SliceDatum G E f) {C : Set X} (hC : C ⊆ interior S.cap) :
    IsCovered G E f (A ∪ C) := by
  obtain ⟨m, P, T, hM, hAT⟩ := h
  obtain ⟨T₁, hM₁, hAT₁, s, hs, N, hN, hSN, hNs, hsN⟩ := hM.exists_straight hG hf S hA hAT
  obtain ⟨P₂, T₂, hM₂, h1, h2⟩ := hM₁.exists_attach hG hf S hs hN hSN hNs hsN
  let L : ((G → Fin m → ℝ) × ℝ × E) ≃L[ℝ]
      (Fin (finrank ℝ ((G → Fin m → ℝ) × ℝ × E)) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨P₃, T₃, hM₃, h3⟩ := hM₂.transport L
  refine ⟨_, P₃, T₃, hM₃, ?_⟩
  rw [h3]
  refine union_subset (hAT₁.trans (interior_mono h1)) (hC.trans (interior_mono fun z hz => ?_))
  simpa using h2 1 z hz

/-- A compact set is covered by a model if there are slice data at all its points that do not belong
to a compact set that is already covered. -/
theorem IsCovered.of_forall_slice
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z)
    {f : X → ℝ} (hf : ∀ (g : G) (z : X), f (g • z) = f z) {A : Set X} (hA : IsCompact A)
    (h : IsCovered G E f A) {B : Set X} (hB : IsCompact B)
    (hS : ∀ z ∈ B, ∃ S : SliceDatum G E f, z ∈ interior S.cap) : IsCovered G E f (A ∪ B) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · rwa [union_empty]
  have : Nonempty (SliceDatum G E f) := ⟨(hS z₀ hz₀).choose⟩
  choose! S hzS using hS
  obtain ⟨t, htB, ht⟩ := hB.elim_nhds_subcover (fun z => interior (S z).cap)
    fun z hz => isOpen_interior.mem_nhds (hzS z hz)
  obtain ⟨K, hK, hKs, hBK⟩ := hB.finite_compact_cover t (fun z => interior (S z).cap)
    (fun _ _ => isOpen_interior) ht
  have key : ∀ u : Finset X, IsCovered G E f (A ∪ ⋃ z ∈ u, K z) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simpa using h
    | insert z u _ ih =>
      rw [Finset.set_biUnion_insert, union_comm (K z), ← union_assoc]
      exact ih.union_slice hG hf (hA.union (u.isCompact_biUnion fun z _ => hK z)) (S z) (hKs z)
  rw [hBK]
  exact key t

/-! ### The equivariant polyhedron -/

/-- **An equivariant polyhedral structure adapted to a sublevel.** Let a finite group `G` act
smoothly on a closed smooth manifold `X`, and let `a` be a regular value of a smooth invariant
function `f`. There are a `G`-invariant compact polyhedron `P` in `G → Fin m → ℝ`, with `G` acting
by translation, and an equivariant homeomorphism `T` from `P` to `X` such that the points with
`f ≤ a` form a compact polyhedron. -/
theorem exists_equivariant_polyhedron
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hfG : ∀ (g : G) (z : X), f (g • z) = f z) {a : ℝ}
    (ha : ∀ z, f z = a → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z)) :
    ∃ (m : ℕ) (P : Set (G → Fin m → ℝ)) (T : P ≃ₜ X) (hP : ∀ g : G, ∀ x ∈ P, shift g x ∈ P),
      IsCompactPolyhedron P ∧ (∀ (g : G) (x : P), T ⟨shift g x, hP g x x.2⟩ = g • T x) ∧
      IsCompactPolyhedron ((↑) '' {x : P | f (T x) ≤ a} : Set (G → Fin m → ℝ)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨0, ∅, Homeomorph.empty, fun _ _ h => h.elim, isCompactPolyhedron_empty,
      fun _ x => x.2.elim, ?_⟩
    have : ((↑) '' {x : (∅ : Set (G → Fin 0 → ℝ)) | f (Homeomorph.empty x) ≤ a} :
        Set (G → Fin 0 → ℝ)) = ∅ := by
      ext x
      simp only [mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨y, -, -⟩
      exact y.2.elim
    rw [this]
    exact isCompactPolyhedron_empty
  -- slice data near the level cover a neighbourhood of the level
  have hlevel : IsCompact {z | f z = a} := (isClosed_eq hf.continuous continuous_const).isCompact
  have h1 := (isCovered_empty f).of_forall_slice hG hfG isCompact_empty hlevel
    fun z hz => exists_sliceDatum_of_mfderiv_surjective hG hf hfG (ha z hz)
  rw [empty_union] at h1
  obtain ⟨m₁, P₁, T₁, hM₁, hA₁⟩ := h1
  obtain ⟨η, hη, hηs⟩ : ∃ η > 0, {z | |f z - a| ≤ η} ⊆ interior (T₁ '' P₁) := by
    by_cases hne : (interior (T₁ '' P₁))ᶜ.Nonempty
    · obtain ⟨z, hz, hmin⟩ := isOpen_interior.isClosed_compl.isCompact.exists_isMinOn hne
        ((hf.continuous.sub continuous_const).abs.continuousOn (f := fun z => |f z - a|))
      have hpos : 0 < |f z - a| := abs_pos.2 fun h => hz (hA₁ (sub_eq_zero.1 h))
      refine ⟨|f z - a| / 2, half_pos hpos, fun t ht => ?_⟩
      by_contra htn
      have h2 : |f z - a| ≤ |f t - a| := hmin htn
      have h3 : |f t - a| ≤ |f z - a| / 2 := ht
      linarith
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
      exact ⟨1, one_pos, by rw [hne]; exact subset_univ _⟩
  -- the function is replaced by a function that is constant away from the level
  let ψ : ℝ → ℝ := fun t => max (a - η / 2) (min (a + η / 2) t)
  have hid : TauCeti.IsPLOn (fun t : ℝ => t) univ :=
    MW.LinearFrame.Cap.isPLOn_clm (ContinuousLinearMap.id ℝ ℝ) univ
  have hψ : TauCeti.IsPLOn ψ univ :=
    MW.LinearFrame.Cap.isPLOn_max (MW.LinearFrame.Cap.isPLOn_const _ _)
      (MW.LinearFrame.Cap.isPLOn_min (MW.LinearFrame.Cap.isPLOn_const _ _) hid)
  have h2 : IsCovered G E (ψ ∘ f) {z | |f z - a| ≤ η} :=
    IsCovered.comp ⟨m₁, P₁, T₁, hM₁, hηs⟩ hψ
  have hcη : IsCompact {z | |f z - a| ≤ η} :=
    (isClosed_le (hf.continuous.sub continuous_const).abs continuous_const).isCompact
  have hcη' : IsCompact {z | η ≤ |f z - a|} :=
    (isClosed_le continuous_const (hf.continuous.sub continuous_const).abs).isCompact
  have h3 := h2.of_forall_slice hG (fun g z => by simp only [Function.comp_apply, hfG]) hcη hcη'
    fun z hz => by
      refine exists_sliceDatum_of_eventually_const hG ?_
      have hz' : η / 2 < |f z - a| := lt_of_lt_of_le (half_lt_self hη) hz
      rcases lt_abs.1 hz' with h | h
      · have h4 : ∀ t, a + η / 2 < t → ψ t = a + η / 2 := fun t ht => by
          simp only [ψ]
          rw [min_eq_left ht.le, max_eq_right (by linarith)]
        have h5 : a + η / 2 < f z := by linarith
        filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds h5)] with t ht
        rw [Function.comp_apply, Function.comp_apply, h4 _ ht, h4 _ h5]
      · have h4 : ∀ t, t < a - η / 2 → ψ t = a - η / 2 := fun t ht => by
          simp only [ψ]
          rw [min_eq_right (by linarith), max_eq_left ht.le]
        have h5 : f z < a - η / 2 := by linarith
        filter_upwards [hf.continuous.continuousAt.eventually (gt_mem_nhds h5)] with t ht
        rw [Function.comp_apply, Function.comp_apply, h4 _ ht, h4 _ h5]
  obtain ⟨m, P, T, hM, hAT⟩ := h3
  have huniv : T '' P = univ := by
    refine eq_univ_of_forall fun z => interior_subset (hAT ?_)
    exact (le_total |f z - a| η).imp id id
  -- the homeomorphism
  have : CompactSpace P := isCompact_iff_compactSpace.1 hM.poly.isCompact
  have hbij : Function.Bijective (fun x : P => T x) := by
    refine ⟨fun x y hxy => Subtype.ext (hM.injOn x.2 y.2 hxy), fun z => ?_⟩
    obtain ⟨x, hx, hxz⟩ := huniv.ge (mem_univ z)
    exact ⟨⟨x, hx⟩, hxz⟩
  have hcont : Continuous fun x : P => T x :=
    continuousOn_iff_continuous_domRestrict.1 hM.continuousOn
  let e : P ≃ₜ X := hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have he : ∀ x : P, e x = T x := fun _ => rfl
  refine ⟨m, P, e, hM.shift_mem, hM.poly, fun g x => ?_, ?_⟩
  · rw [he, he, hM.map_shift g x x.2]
  · obtain ⟨C, -, hC⟩ := hM.height.exists_smallOn hM.poly
    have h4 : ((↑) '' {x : P | f (e x) ≤ a} : Set (G → Fin m → ℝ)) =
        P ∩ ((ψ ∘ f) ∘ T) ⁻¹' convexHull ℝ (({min (-C) a, a} : Finset ℝ) : Set ℝ) := by
      have hψa : ∀ t, ψ t ≤ a ↔ t ≤ a := fun t => by
        simp only [ψ, max_le_iff, min_le_iff]
        constructor
        · rintro ⟨-, h | h⟩ <;> linarith
        · exact fun h => ⟨by linarith, Or.inr h⟩
      ext x
      rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
        segment_eq_Icc (min_le_right _ _)]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, (min_le_left _ _).trans (abs_le.1 (hC y y.2).1).1, (hψa _).2 hy⟩
      · rintro ⟨hx, -, h⟩
        exact ⟨⟨x, hx⟩, (hψa _).1 h, rfl⟩
    rw [h4]
    exact hM.poly.inter_preimage hM.height (isCompactPolyhedron_convexHull_finset _)

/-! ### The equivariant triangulation -/

variable (G) in
/-- The action of `G` on `G → W` by translation, as a representation. -/
noncomputable def shiftRepresentation (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Representation ℝ G (G → W) where
  toFun g := (shift g : (G → W) →L[ℝ] (G → W))
  map_one' := by ext1 x; exact shift_one x
  map_mul' g h := by ext1 x; exact (shift_shift g h x).symm

omit [Fintype G] in
@[simp]
theorem shiftRepresentation_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (g : G)
    (x : G → W) : shiftRepresentation G W g x = shift g x := rfl

/-- **Equivariant triangulations of closed smooth manifolds with a finite group action, adapted to a
sublevel.** Let a finite group `G` act smoothly on a closed smooth manifold `X`, and let `a` be a
regular value of a smooth invariant function `f`. There are a finite simplicial complex `K` in
`G → Fin m → ℝ` whose set of faces is invariant under translation by `G`, and an equivariant
homeomorphism `T` from its space to `X`, such that the points with `f ≤ a` form a subcomplex. If a
vertex and its image under an element of `G` belong to one face, they are equal. -/
theorem exists_equivariant_triangulation
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hfG : ∀ (g : G) (z : X), f (g • z) = f z) {a : ℝ}
    (ha : ∀ z, f z = a → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z)) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (G → Fin m → ℝ)) (T : K.space ≃ₜ X)
      (hK : ∀ g : G, ∀ x ∈ K.space, shift g x ∈ K.space), K.faces.Finite ∧
      (∀ g : G, ∀ s ∈ K.faces, ∃ t ∈ K.faces, (t : Set (G → Fin m → ℝ)) = shift g '' s) ∧
      (∀ g : G, ∀ s ∈ K.faces, ∀ v ∈ s, shift g v ∈ s → shift g v = v) ∧
      (∀ (g : G) (x : K.space), T ⟨shift g x, hK g x x.2⟩ = g • T x) ∧
      (subcomplexIn K ((↑) '' {x : K.space | f (T x) ≤ a})).space =
        (↑) '' {x : K.space | f (T x) ≤ a} := by
  classical
  obtain ⟨m, P, T, hP, hpoly, hT, hsub⟩ := exists_equivariant_polyhedron hG hf hfG ha
  obtain ⟨K, ⟨hKf, rfl⟩, hKs, hKG, hKr⟩ := hpoly.exists_invariant_triangulation
    (shiftRepresentation G (Fin m → ℝ)) hP (J := Unit) (fun _ => hsub)
    (fun _ => by rintro _ ⟨x, -, rfl⟩; exact x.2)
  exact ⟨m, K, T, hP, hKf, fun g s hs => ⟨_, hKG g s hs, Finset.coe_image⟩, hKr, hT, hKs ()⟩

/-- **Equivariant triangulations of closed smooth manifolds with a finite group action.** A closed
smooth manifold with a smooth action of a finite group `G` is equivariantly homeomorphic to the
space of a finite simplicial complex in `G → Fin m → ℝ` whose set of faces is invariant under
translation by `G`, and in which a vertex and its image under an element of `G` belong to one face
only if they are equal. -/
theorem exists_equivariant_triangulation_closed
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (G → Fin m → ℝ)) (T : K.space ≃ₜ X)
      (hK : ∀ g : G, ∀ x ∈ K.space, shift g x ∈ K.space), K.faces.Finite ∧
      (∀ g : G, ∀ s ∈ K.faces, ∃ t ∈ K.faces, (t : Set (G → Fin m → ℝ)) = shift g '' s) ∧
      (∀ g : G, ∀ s ∈ K.faces, ∀ v ∈ s, shift g v ∈ s → shift g v = v) ∧
      ∀ (g : G) (x : K.space), T ⟨shift g x, hK g x x.2⟩ = g • T x := by
  obtain ⟨m, K, T, hK, h1, h2, h3, h4, -⟩ := exists_equivariant_triangulation (f := fun _ : X => 0)
    (a := 1) hG contMDiff_const (fun _ _ => rfl) fun _ h => absurd h zero_ne_one
  exact ⟨m, K, T, hK, h1, h2, h3, h4⟩

/-- **Equivariant triangulations of regular sublevels.** Let a finite group `G` act smoothly on a
closed smooth manifold `X`, and let `a` be a regular value of a smooth invariant function `f`. There
are a finite simplicial complex `K` in `G → Fin m → ℝ` whose set of faces is invariant under
translation by `G`, and an equivariant homeomorphism from its space to the compact manifold with
boundary `{f ≤ a}`. If a vertex and its image under an element of `G` belong to one face, they are
equal. -/
theorem exists_equivariant_triangulation_sublevel
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hfG : ∀ (g : G) (z : X), f (g • z) = f z) {a : ℝ}
    (ha : ∀ z, f z = a → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z)) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (G → Fin m → ℝ)) (T : K.space ≃ₜ {x : X | f x ≤ a})
      (hK : ∀ g : G, ∀ x ∈ K.space, shift g x ∈ K.space), K.faces.Finite ∧
      (∀ g : G, ∀ s ∈ K.faces, ∃ t ∈ K.faces, (t : Set (G → Fin m → ℝ)) = shift g '' s) ∧
      (∀ g : G, ∀ s ∈ K.faces, ∀ v ∈ s, shift g v ∈ s → shift g v = v) ∧
      ∀ (g : G) (x : K.space), (T ⟨shift g x, hK g x x.2⟩ : X) = g • (T x : X) := by
  obtain ⟨m, K, T, hK, hKf, hKs, hKr, hT, hsub⟩ := exists_equivariant_triangulation hG hf hfG ha
  set S : Set (G → Fin m → ℝ) := (↑) '' {x : K.space | f (T x) ≤ a} with hS
  have hSK : S ⊆ K.space := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hSg : ∀ g : G, ∀ x ∈ S, shift g x ∈ S := by
    rintro g _ ⟨x, hx, rfl⟩
    refine ⟨⟨shift g x, hK g x x.2⟩, ?_, rfl⟩
    rw [mem_ofPred_eq, hT, hfG]
    exact hx
  let φ : S → X := fun x => T ⟨x, hSK x.2⟩
  have hφ : Topology.IsEmbedding φ :=
    T.isEmbedding.comp (Topology.IsEmbedding.inclusion hSK)
  have hrange : range φ = {x : X | f x ≤ a} := by
    ext z
    constructor
    · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨T.symm z, ⟨T.symm z, by rwa [mem_ofPred_eq, T.apply_symm_apply], rfl⟩⟩,
        T.apply_symm_apply z⟩
  refine ⟨m, subcomplexIn K S, (Homeomorph.setCongr hsub).trans
    (hφ.toHomeomorph.trans (Homeomorph.setCongr hrange)), fun g x hx => ?_,
    hKf.subset (subcomplexIn_le K S), fun g s hs => ?_, fun g s hs => hKr g s hs.1,
    fun g x => ?_⟩
  · rw [hsub] at hx ⊢
    exact hSg g x hx
  · obtain ⟨t, ht, hts⟩ := hKs g s hs.1
    refine ⟨t, ⟨ht, ?_⟩, hts⟩
    rw [hts]
    have h1 := LinearMap.image_convexHull (shiftRepresentation G (Fin m → ℝ) g) (s : Set _)
    change shift g '' _ = convexHull ℝ (shift g '' _) at h1
    rw [← h1]
    rintro _ ⟨x, hx, rfl⟩
    exact hSg g x (hs.2 hx)
  · exact hT g ⟨x, hSK (hsub.subset x.2)⟩

end TopComb.EquivariantTriangulation
