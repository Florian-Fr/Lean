module

public import TopComb.EquivariantTriangulation.Model

@[expose] public section

/-!
# Attaching the polytopes of a slice datum to a polyhedral model

Let `(P, T)` be a polyhedral model of a part of the `G`-manifold `X`, where `P` lies in `G → W`, and
`S` a slice datum in whose chart `T` is piecewise linear near the polytope of `S`. The polytopes
`g · S.hull` are attached to `P` inside the larger space `G → (G → W) × ℝ × E`
(`IsModel.exists_attach`). The coordinate at `a : G` of a point has three parts: the
point of `P`, translated by `a⁻¹` and cut off near the polytopes; a cut-off function `q` for the
translate by `a` of the polytope; and the point of the chart. In these coordinates the
polytopes and the polyhedron `P` agree near their intersection.

* `exists_isPLOn_cutoff`: PL cut-off of a vector-valued PL map.
* `Slots`: the three functions on `P`; `slotMap`: the embedding of `P`; `SliceDatum.patch`: the
  embedding of the chart.
* `IsModel.exists_attach`: the polyhedron with the polytopes attached is a model.
-/

open Set Metric Geometry TauCeti Module Filter Topology
open scoped Manifold ContDiff

namespace TopComb.EquivariantTriangulation

/-! ### Piecewise-linear tools -/

section PL

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A PL map into a finite-dimensional space can be cut off by a PL function `q`: there is a PL map
that agrees with it where `q = 1` and vanishes where `q = 0`. -/
theorem exists_isPLOn_cutoff [FiniteDimensional ℝ F] {P : Set V} (hP : IsCompactPolyhedron P)
    {s : V → F} (hs : TauCeti.IsPLOn s P) {q : V → ℝ} (hq : TauCeti.IsPLOn q P) :
    ∃ h : V → F, TauCeti.IsPLOn h P ∧ (∀ x ∈ P, q x = 1 → h x = s x) ∧
      ∀ x ∈ P, q x = 0 → h x = 0 := by
  let B := Module.finBasis ℝ F
  have hcoord : ∀ i, TauCeti.IsPLOn (fun x => B.coord i (s x)) P := fun i =>
    (MW.LinearFrame.Cap.isPLOn_linearMap (B.coord i) univ).comp hs fun _ _ => mem_univ _
  choose C _ hC using fun i => (hcoord i).exists_smallOn hP
  refine ⟨fun x => ∑ i, IsPLLimitOn.cut (C i * q x) (B.coord i (s x)) • B i,
    isPLOn_sum _ fun i _ => ?_, fun x hx h1 => ?_, fun x hx h0 => ?_⟩
  · refine MW.LinearFrame.Cap.isPLOn_smul_const (TauCeti.IsPLOn.cut ?_ (hcoord i)) _
    simpa [mul_comm] using MW.LinearFrame.Cap.isPLOn_smul_const hq (C i)
  · simp only [h1, mul_one]
    rw [Finset.sum_congr rfl fun i _ => by rw [IsPLLimitOn.cut_of_abs_le (hC i x hx).1]]
    exact B.sum_repr (s x)
  · simp [h0, IsPLLimitOn.cut_zero]

/-- Gluing a map that is PL on finitely many compact polyhedra. -/
theorem isPLOn_iUnion {ι : Type*} [Finite ι] {P : ι → Set V} (hP : ∀ i, IsCompactPolyhedron (P i))
    {s : V → F} (hs : ∀ i, TauCeti.IsPLOn s (P i)) : TauCeti.IsPLOn s (⋃ i, P i) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ A : Finset ι, IsCompactPolyhedron (⋃ i ∈ A, P i) ∧
      TauCeti.IsPLOn s (⋃ i ∈ A, P i) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨isCompactPolyhedron_empty,
        (MW.LinearFrame.Cap.isPLOn_const (0 : F) ∅).congr fun _ h => h.elim⟩
    | insert i A _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(hP i).union ih.1, TopComb.isPLOn_union (hP i) ih.1 (hs i) ih.2⟩
  simpa using (key Finset.univ).2

/-- The inverse of an injective PL map on a compact polyhedron is PL. -/
theorem isPLOn_invFunOn [FiniteDimensional ℝ F] {P : Set V} (hP : IsCompactPolyhedron P) {j : V → F}
    (hj : TauCeti.IsPLOn j P) (hinj : InjOn j P) :
    TauCeti.IsPLOn (Function.invFunOn j P) (j '' P) := by
  obtain ⟨-, g, -, hg, -, hge⟩ := (PLEquiv.ofInjOn hP hj hinj).exists_maps
  exact hg.congr fun y hy => (hge ⟨y, hy⟩).symm

end PL

variable {G E X W : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]

/-- The increments of a smooth map into a finite-dimensional space are bounded by the sum of the
increments of finitely many smooth functions. -/
theorem exists_gauge_vector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Θ : X → F} (hΘ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Θ) :
    ∃ l : List (X → ℝ), (∀ θ ∈ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) ∧
      ∀ z t, ‖Θ z - Θ t‖ ≤ gauge l z t := by
  let B := Module.finBasis ℝ F
  let φ : Fin (finrank ℝ F) → F →L[ℝ] ℝ := fun i =>
    ‖B i‖ • LinearMap.toContinuousLinearMap (B.coord i)
  refine ⟨Finset.univ.toList.map fun i => φ i ∘ Θ, ?_, fun z t => ?_⟩
  · intro θ hθ
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hθ
    exact (φ i).contDiff.contMDiff.comp hΘ
  · have h1 : gauge (Finset.univ.toList.map fun i => φ i ∘ Θ) z t =
        ∑ i, |φ i (Θ z) - φ i (Θ t)| := by
      rw [gauge, List.map_map, ← Finset.sum_map_toList]
      rfl
    rw [h1]
    calc ‖Θ z - Θ t‖ = ‖∑ i, B.coord i (Θ z - Θ t) • B i‖ := by
          rw [show ∑ i, B.coord i (Θ z - Θ t) • B i = Θ z - Θ t from B.sum_repr _]
      _ ≤ ∑ i, ‖B.coord i (Θ z - Θ t) • B i‖ := norm_sum_le _ _
      _ = ∑ i, |φ i (Θ z) - φ i (Θ t)| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← map_sub, norm_smul]
          simp only [φ, smul_apply, smul_eq_mul, abs_mul, abs_norm]
          rw [mul_comm]; rfl

/-! ### The slots -/

/-- The three functions on a model `(P, T)` that define its embedding into `G → (G → W) × ℝ × E`,
for a slice datum `S` and a cut-off function `μ`: the map `r` is the identity cut off near the
translates of the polytope of `S`, the function `q` equals `1` where `μ (T x) = 1`, and `h` is the
chart composed with `T`, cut off outside the source of the chart. -/
structure Slots [Fintype G] {f : X → ℝ} (S : SliceDatum G E f) (P : Set (G → W)) (T : (G → W) → X)
    (μ : X → ℝ) (r : (G → W) → (G → W)) (q : (G → W) → ℝ) (h : (G → W) → E) : Prop where
  isPLOn_r : TauCeti.IsPLOn r P
  isPLOn_q : TauCeti.IsPLOn q P
  isPLOn_h : TauCeti.IsPLOn h P
  q_eq_one : ∀ x ∈ P, μ (T x) = 1 → q x = 1
  h_eq : ∀ x ∈ P, q x ≠ 0 → T x ∈ S.e.source ∧ h x = S.e (T x)
  eq_zero : ∀ x ∈ P, T x ∉ S.e.source → q x = 0 ∧ h x = 0
  r_eq_self : ∀ x ∈ P, (∀ g : G, q (shift g x) = 0) → r x = x
  r_eq_zero : ∀ x ∈ P, (∃ g : G, q (shift g x) = 1) → r x = 0

/-- The embedding of a model into the larger space. -/
def slotMap (r : (G → W) → (G → W)) (q : (G → W) → ℝ) (h : (G → W) → E) (x : G → W) (a : G) :
    (G → W) × ℝ × E := (r (shift a⁻¹ x), q (shift a⁻¹ x), h (shift a⁻¹ x))

theorem slotMap_shift [Fintype G] (r : (G → W) → (G → W)) (q : (G → W) → ℝ) (h : (G → W) → E)
    (g : G)
    (x : G → W) : slotMap r q h (shift g x) = shift g (slotMap r q h x) := by
  ext1 a
  simp [slotMap]

namespace SliceDatum

variable {f : X → ℝ} (S : SliceDatum G E f)

open Classical in
variable (W) in
/-- The embedding of the chart of a slice datum into the larger space. -/
noncomputable def patch (y : E) (a : G) : (G → W) × ℝ × E :=
  if a ∈ S.H then (0, 1, S.σ a⁻¹ y) else 0

omit [NormedSpace ℝ W] in
theorem patch_of_mem {a : G} (ha : a ∈ S.H) (y : E) : S.patch W y a = (0, 1, S.σ a⁻¹ y) := by
  simp [patch, ha]

omit [NormedSpace ℝ W] in
theorem patch_of_notMem {a : G} (ha : a ∉ S.H) (y : E) : S.patch W y a = 0 := by
  simp [patch, ha]

theorem shift_patch_self [Fintype G] (g : G) (y : E) : shift g (S.patch W y) g = (0, 1, y) := by
  rw [shift_apply, inv_mul_cancel, S.patch_of_mem S.H.one_mem, inv_one, S.σ_one]

theorem patch_σ [Fintype G] {k : G} (hk : k ∈ S.H) (y : E) :
    S.patch W (S.σ k y) = shift k (S.patch W y) := by
  ext1 a
  rw [shift_apply]
  by_cases ha : a ∈ S.H
  · rw [S.patch_of_mem ha, S.patch_of_mem (S.H.mul_mem (S.H.inv_mem hk) ha),
      ← S.σ_mul _ (S.H.inv_mem ha) _ hk, mul_inv_rev, inv_inv]
  · rw [S.patch_of_notMem ha, S.patch_of_notMem fun h => ha (by
      simpa using S.H.mul_mem hk h)]

theorem isPLOn_patch [Fintype G] (A : Set E) :
    TauCeti.IsPLOn (S.patch W) A := by
  refine isPLOn_pi_of_forall fun a => ?_
  by_cases ha : a ∈ S.H
  · exact ((MW.LinearFrame.Cap.isPLOn_const (0 : G → W) A).prodMk
      ((MW.LinearFrame.Cap.isPLOn_const (1 : ℝ) A).prodMk
        (MW.LinearFrame.Cap.isPLOn_clm (S.σ a⁻¹) A))).congr fun y _ => S.patch_of_mem ha y
  · exact (MW.LinearFrame.Cap.isPLOn_const (0 : (G → W) × ℝ × E) A).congr
      fun y _ => S.patch_of_notMem ha y

omit [NormedSpace ℝ W] in
theorem norm_patch_sub_le [Fintype G] (y y' : E) :
    ‖S.patch W y - S.patch W y'‖ ≤ (∑ a, ‖S.σ a‖) * ‖y - y'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [Pi.sub_apply]
  by_cases ha : a ∈ S.H
  · rw [S.patch_of_mem ha, S.patch_of_mem ha]
    have : ((0, 1, S.σ a⁻¹ y) : (G → W) × ℝ × E) - (0, 1, S.σ a⁻¹ y') =
        (0, 0, S.σ a⁻¹ (y - y')) := by simp
    rw [this, Prod.norm_mk, Prod.norm_mk, norm_zero, norm_zero, max_eq_right (by positivity),
      max_eq_right (by positivity)]
    refine ((S.σ a⁻¹).le_opNorm _).trans ?_
    gcongr
    exact Finset.single_le_sum (f := fun a => ‖S.σ a‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ _)
  · rw [S.patch_of_notMem ha, S.patch_of_notMem ha, sub_self, norm_zero]
    positivity

/-- Two translates of the chart agree in the larger space only at points that correspond to the same
point of the manifold. -/
theorem smul_symm_eq_of_shift_patch_eq [Fintype G] {g g' : G} {y y' : E} (hy' : y' ∈ S.e.target)
    (h : shift g (S.patch W y) = shift g' (S.patch W y')) :
    g • S.e.symm y = g' • S.e.symm y' := by
  have h1 := congrFun h g
  rw [S.shift_patch_self, shift_apply] at h1
  have hk : g'⁻¹ * g ∈ S.H := by
    by_contra hk
    rw [S.patch_of_notMem hk] at h1
    simpa using congrArg (fun p => p.2.1) h1
  rw [S.patch_of_mem hk] at h1
  have h2 : y = S.σ (g'⁻¹ * g)⁻¹ y' := congrArg (fun p => p.2.2) h1
  rw [h2, S.symm_σ (S.H.inv_mem hk) hy', smul_smul]
  simp

end SliceDatum

namespace Slots

variable [Fintype G] {f : X → ℝ} {S : SliceDatum G E f} {P : Set (G → W)} {T : (G → W) → X}
  {μ : X → ℝ} {r : (G → W) → (G → W)} {q : (G → W) → ℝ} {h : (G → W) → E}

theorem isPLOn_slotMap (hM : IsModel E f P T) (hs : Slots S P T μ r q h) :
    TauCeti.IsPLOn (slotMap r q h) P := by
  refine isPLOn_pi_of_forall fun a => ?_
  have ha := MW.LinearFrame.Cap.isPLOn_clm (shift a⁻¹ : (G → W) →L[ℝ] (G → W)) P
  exact (hs.isPLOn_r.comp ha (hM.shift_mem _)).prodMk
    ((hs.isPLOn_q.comp ha (hM.shift_mem _)).prodMk (hs.isPLOn_h.comp ha (hM.shift_mem _)))

/-- The embedding of the model agrees with the embedding of the chart near the polytope. -/
theorem slotMap_eq (hM : IsModel E f P T) (hs : Slots S P T μ r q h)
    (hμH : ∀ k ∈ S.H, ∀ z, μ (k • z) = μ z) {x : G → W} (hx : x ∈ P) {g : G}
    (hg : μ (g⁻¹ • T x) = 1) :
    slotMap r q h x = shift g (S.patch W (S.e (g⁻¹ • T x))) := by
  have hxg := hM.shift_mem g⁻¹ x hx
  have hq := hs.q_eq_one _ hxg (by rwa [hM.map_shift _ _ hx])
  have hsrc := (hs.h_eq _ hxg (by rw [hq]; exact one_ne_zero)).1
  rw [hM.map_shift _ _ hx] at hsrc
  ext1 a
  have hxa := hM.shift_mem a⁻¹ x hx
  have hTa : T (shift a⁻¹ x) = (g⁻¹ * a)⁻¹ • g⁻¹ • T x := by
    rw [hM.map_shift _ _ hx, smul_smul]; simp
  have hr : r (shift a⁻¹ x) = 0 := hs.r_eq_zero _ hxa ⟨g⁻¹ * a, by simpa using hq⟩
  rw [shift_apply]
  by_cases ha : g⁻¹ * a ∈ S.H
  · have ha' := S.H.inv_mem ha
    have hqa := hs.q_eq_one _ hxa (by rw [hTa, hμH _ ha', hg])
    have hha := (hs.h_eq _ hxa (by rw [hqa]; exact one_ne_zero)).2
    rw [S.patch_of_mem ha, slotMap, hr, hqa, hha, hTa, S.e_smul _ ha' _ hsrc]
  · have hn : T (shift a⁻¹ x) ∉ S.e.source := by
      rw [hTa]
      exact fun hn => ha (by simpa using S.H.inv_mem (S.mem_H _ _ hsrc hn))
    rw [S.patch_of_notMem ha, slotMap, hr, (hs.eq_zero _ hxa hn).1, (hs.eq_zero _ hxa hn).2]
    rfl

theorem eq_smul_of_slotMap_eq (hM : IsModel E f P T) (hs : Slots S P T μ r q h) {x : G → W}
    (hx : x ∈ P) {g : G} {y : E} (hxy : slotMap r q h x = shift g (S.patch W y)) :
    T x = g • S.e.symm y := by
  have h1 := congrFun hxy g
  rw [S.shift_patch_self] at h1
  have hq : q (shift g⁻¹ x) = 1 := congrArg (fun p => p.2.1) h1
  have hh : h (shift g⁻¹ x) = y := congrArg (fun p => p.2.2) h1
  obtain ⟨h2, h3⟩ := hs.h_eq _ (hM.shift_mem _ x hx) (by rw [hq]; exact one_ne_zero)
  rw [← hh, h3, S.e.left_inv h2, hM.map_shift _ _ hx, smul_inv_smul]

theorem injOn_slotMap (hM : IsModel E f P T) (hs : Slots S P T μ r q h) :
    InjOn (slotMap r q h) P := by
  intro x hx y hy hxy
  by_cases hex : ∃ g : G, q (shift g⁻¹ x) ≠ 0
  · obtain ⟨g, hg⟩ := hex
    have h1 := congrFun hxy g
    have hq : q (shift g⁻¹ x) = q (shift g⁻¹ y) := congrArg (fun p => p.2.1) h1
    have hh : h (shift g⁻¹ x) = h (shift g⁻¹ y) := congrArg (fun p => p.2.2) h1
    obtain ⟨h2, h3⟩ := hs.h_eq _ (hM.shift_mem _ x hx) hg
    obtain ⟨h4, h5⟩ := hs.h_eq _ (hM.shift_mem _ y hy) (hq ▸ hg)
    rw [h3, h5] at hh
    have h6 := hM.injOn (hM.shift_mem _ x hx) (hM.shift_mem _ y hy) (S.e.injOn h2 h4 hh)
    simpa using congrArg (shift g) h6
  · have h0 : ∀ g : G, q (shift g x) = 0 := fun g => by
      by_contra hg
      exact hex ⟨g⁻¹, by rwa [inv_inv]⟩
    have h0' : ∀ g : G, q (shift g y) = 0 := fun g => by
      have h1 : q (shift g⁻¹⁻¹ x) = q (shift g⁻¹⁻¹ y) :=
        congrArg (fun p => p.2.1) (congrFun hxy g⁻¹)
      rw [inv_inv] at h1
      rw [← h1, h0]
    have h1 : r (shift 1⁻¹ x) = r (shift 1⁻¹ y) := congrArg (fun p => p.1) (congrFun hxy 1)
    simpa [hs.r_eq_self x hx h0, hs.r_eq_self y hy h0'] using h1

/-- **Existence of the slots.** If the PL map `s` agrees with the chart composed with `T` at the
points with image in `N`, and `μ` has support in `N`, then there are slots. -/
theorem exists_slots [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] (hM : IsModel E f P T)
    (hμ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ μ) {N : Set X} (hN : N ⊆ S.e.source)
    (hμN : tsupport μ ⊆ N) {s : (G → W) → E} (hs : TauCeti.IsPLOn s P)
    (hsN : ∀ x ∈ P, T x ∈ N → s x = S.e (T x)) :
    ∃ r q h, Slots S P T μ r q h := by
  classical
  obtain ⟨a, ha, hasmall⟩ := hM.limit μ hμ (1 / 8) (by norm_num)
  have ha' : ∀ x ∈ P, |a x - μ (T x)| ≤ 1 / 8 := fun x hx => (hasmall x hx).1
  have hclamp : ∀ c d : ℝ, TauCeti.IsPLOn (fun x => max 0 (min 1 (a x * c - d))) P := fun c d =>
    MW.LinearFrame.Cap.isPLOn_max (MW.LinearFrame.Cap.isPLOn_const 0 _)
      (MW.LinearFrame.Cap.isPLOn_min (MW.LinearFrame.Cap.isPLOn_const 1 _)
        (MW.LinearFrame.Cap.isPLOn_sub (MW.LinearFrame.Cap.isPLOn_smul_const ha c)
          (MW.LinearFrame.Cap.isPLOn_const d _)))
  set q : (G → W) → ℝ := fun x => max 0 (min 1 (a x * 2 - 1 / 2)) with hq
  set q₁ : (G → W) → ℝ := fun x => max 0 (min 1 (a x * 8 - 1)) with hq₁
  have hq0 : ∀ x, 0 ≤ q x := fun x => le_max_left _ _
  have hq1 : ∀ x, q x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hqa : ∀ x, q x ≠ 0 → 1 / 4 < a x := fun x hx => by
    by_contra hle
    exact hx (max_eq_left ((min_le_right _ _).trans (by linarith)))
  have hq₁a : ∀ x, 1 / 4 ≤ a x → q₁ x = 1 := fun x hx => by
    simp only [hq₁]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hq₁0 : ∀ x, a x ≤ 1 / 8 → q₁ x = 0 := fun x hx =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hTN : ∀ x, μ (T x) ≠ 0 → T x ∈ N := fun x hx => hμN (subset_tsupport μ hx)
  obtain ⟨h, hh, hh1, hh0⟩ := exists_isPLOn_cutoff hM.poly hs (hclamp 8 1)
  -- the maximum over the group
  let m : (G → W) → ℝ := fun x => Finset.univ.sup' ⟨(1 : G), Finset.mem_univ _⟩
    fun g => q (shift g x)
  have hm : TauCeti.IsPLOn m P := isPLOn_finset_sup' _ fun g _ =>
    (hclamp 2 (1 / 2)).comp (MW.LinearFrame.Cap.isPLOn_clm (shift g) P) (hM.shift_mem g)
  obtain ⟨r, hr, hr1, hr0⟩ := exists_isPLOn_cutoff hM.poly
    (MW.LinearFrame.Cap.isPLOn_clm (ContinuousLinearMap.id ℝ (G → W)) P)
    (MW.LinearFrame.Cap.isPLOn_sub (MW.LinearFrame.Cap.isPLOn_const 1 P) hm)
  refine ⟨r, q, h, hr, hclamp 2 (1 / 2), hh, fun x hx h1 => ?_, fun x hx hx0 => ?_,
    fun x hx hxs => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_⟩
  · have := abs_le.1 (ha' x hx)
    simp only [hq]
    rw [min_eq_left (by linarith [this.1]), max_eq_right zero_le_one]
  · have h1 := hqa x hx0
    have h2 := abs_le.1 (ha' x hx)
    have h3 := hTN x (by linarith [h2.2] : 0 < μ (T x)).ne'
    exact ⟨hN h3, by rw [hh1 x hx (hq₁a x h1.le), hsN x hx h3]⟩
  · have h1 : μ (T x) = 0 := by
      by_contra h1
      exact hxs (hN (hTN x h1))
    have h2 := abs_le.1 (ha' x hx)
    rw [h1, sub_zero] at h2
    refine ⟨?_, hh0 x hx (hq₁0 x h2.2)⟩
    by_contra h3
    linarith [hqa x h3, h2.2]
  · refine hr1 x hx ?_
    have : m x = 0 := le_antisymm (Finset.sup'_le _ _ fun g _ => (h0 g).le)
      ((h0 1).ge.trans (Finset.le_sup' (fun g => q (shift g x)) (Finset.mem_univ 1)))
    rw [this, sub_zero]
  · refine hr0 x hx ?_
    obtain ⟨g, hg⟩ := h1
    have : m x = 1 := le_antisymm (Finset.sup'_le _ _ fun g _ => hq1 _)
      (hg.ge.trans (Finset.le_sup' (fun g => q (shift g x)) (Finset.mem_univ g)))
    rw [this, sub_self]

end Slots

/-! ### The glued polyhedron -/

/-- The image of the model `P` in the larger space together with the translates of the polytope. -/
noncomputable def gluedSet {f : X → ℝ} (S : SliceDatum G E f) (P : Set (G → W))
    (r : (G → W) → (G → W))
    (q : (G → W) → ℝ) (h : (G → W) → E) : Set (G → (G → W) × ℝ × E) :=
  slotMap r q h '' P ∪ ⋃ g : G, (fun y => fun a => S.patch W y (g⁻¹ * a)) '' S.hull

/-- A map on the glued polyhedron that is given by `T` on the model and by the inverse of the
chart on the polytopes. -/
structure IsGlued [Fintype G] {f : X → ℝ} (S : SliceDatum G E f) (P : Set (G → W))
    (T : (G → W) → X) (μ : X → ℝ) (r : (G → W) → (G → W)) (q : (G → W) → ℝ) (h : (G → W) → E)
    (T' : (G → (G → W) × ℝ × E) → X) : Prop extends Slots S P T μ r q h where
  model : IsModel E f P T
  invariant : ∀ k ∈ S.H, ∀ z, μ (k • z) = μ z
  map_slotMap : ∀ x ∈ P, T' (slotMap r q h x) = T x
  map_patch : ∀ g : G, ∀ y ∈ S.hull, T' (shift g (S.patch W y)) = g • S.e.symm y

namespace IsGlued

variable [Fintype G] {f : X → ℝ} {S : SliceDatum G E f} {P : Set (G → W)} {T : (G → W) → X}
  {μ : X → ℝ} {r : (G → W) → (G → W)} {q : (G → W) → ℝ} {h : (G → W) → E}
  {T' : (G → (G → W) × ℝ × E) → X}

/-- The map on the glued polyhedron exists. -/
theorem exists_isGlued (hM : IsModel E f P T) (hs : Slots S P T μ r q h)
    (hμH : ∀ k ∈ S.H, ∀ z, μ (k • z) = μ z) : ∃ T', IsGlued S P T μ r q h T' := by
  classical
  let T' : (G → (G → W) × ℝ × E) → X := fun p =>
    if hp : ∃ x ∈ P, slotMap r q h x = p then T hp.choose else
      if hp : ∃ g : G, ∃ y ∈ S.hull, shift g (S.patch W y) = p then
        hp.choose • S.e.symm hp.choose_spec.choose else T 0
  refine ⟨T', hs, hM, hμH, fun x hx => ?_, fun g y hy => ?_⟩
  · have hp : ∃ x' ∈ P, slotMap r q h x' = slotMap r q h x := ⟨x, hx, rfl⟩
    simp only [T']
    rw [dite_eq_left hp, hs.injOn_slotMap hM hp.choose_spec.1 hx hp.choose_spec.2]
  · simp only [T']
    by_cases hp : ∃ x ∈ P, slotMap r q h x = shift g (S.patch W y)
    · rw [dite_eq_left hp]
      exact hs.eq_smul_of_slotMap_eq hM hp.choose_spec.1 hp.choose_spec.2
    · have hp' : ∃ g' : G, ∃ y' ∈ S.hull, shift g' (S.patch W y') = shift g (S.patch W y) :=
        ⟨g, y, hy, rfl⟩
      rw [dite_eq_right hp, dite_eq_left hp']
      exact S.smul_symm_eq_of_shift_patch_eq (S.hull_subset hy) hp'.choose_spec.choose_spec.2

theorem mem_gluedSet {p : G → (G → W) × ℝ × E} : p ∈ gluedSet S P r q h ↔
    (∃ x ∈ P, slotMap r q h x = p) ∨ ∃ g : G, ∃ y ∈ S.hull, shift g (S.patch W y) = p := by
  simp only [gluedSet, mem_union, mem_image, mem_iUnion]
  rfl

theorem isPLOn_shift_patch (g : G) (A : Set E) :
    TauCeti.IsPLOn (fun y => shift g (S.patch W y)) A := by
  have h1 := MW.LinearFrame.Cap.isPLOn_clm
    (shift g : (G → (G → W) × ℝ × E) →L[ℝ] (G → (G → W) × ℝ × E)) univ
  exact h1.comp (S.isPLOn_patch A) fun _ _ => mem_univ _

theorem isCompactPolyhedron_patches [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] :
    IsCompactPolyhedron (⋃ g : G, (fun y => shift g (S.patch W y)) '' S.hull) :=
  IsCompactPolyhedron.iUnion fun g =>
    (isCompactPolyhedron_convexHull_finset S.verts).image (isPLOn_shift_patch g _)

theorem isCompactPolyhedron_gluedSet [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (hT : IsGlued S P T μ r q h T') : IsCompactPolyhedron (gluedSet S P r q h) :=
  (hT.model.poly.image (hT.toSlots.isPLOn_slotMap hT.model)).union isCompactPolyhedron_patches

theorem shift_mem_gluedSet (hT : IsGlued S P T μ r q h T') (g : G) {p : G → (G → W) × ℝ × E}
    (hp : p ∈ gluedSet S P r q h) : shift g p ∈ gluedSet S P r q h := by
  rcases mem_gluedSet.1 hp with ⟨x, hx, rfl⟩ | ⟨g', y, hy, rfl⟩
  · exact mem_gluedSet.2 (Or.inl ⟨shift g x, hT.model.shift_mem g x hx, slotMap_shift _ _ _ _ _⟩)
  · exact mem_gluedSet.2 (Or.inr ⟨g * g', y, hy, (shift_shift _ _ _).symm⟩)

theorem map_shift (hT : IsGlued S P T μ r q h T') (g : G) {p : G → (G → W) × ℝ × E}
    (hp : p ∈ gluedSet S P r q h) : T' (shift g p) = g • T' p := by
  rcases mem_gluedSet.1 hp with ⟨x, hx, rfl⟩ | ⟨g', y, hy, rfl⟩
  · rw [← slotMap_shift, hT.map_slotMap _ (hT.model.shift_mem g x hx), hT.map_slotMap x hx,
      hT.model.map_shift g x hx]
  · rw [shift_shift, hT.map_patch _ _ hy, hT.map_patch _ _ hy, smul_smul]

/-- A function with support where `μ = 1`, translated by `g`, is a product of a coordinate and a
smooth function of another coordinate at the slot `g`. -/
theorem apply_inv_smul_eq (hT : IsGlued S P T μ r q h T') {φ : X → ℝ}
    (hφ : ∀ z, φ z ≠ 0 → z ∈ S.e.source ∧ μ z = 1) (g : G) {p : G → (G → W) × ℝ × E}
    (hp : p ∈ gluedSet S P r q h) :
    φ (g⁻¹ • T' p) = (p g).2.1 * S.extend φ (p g).2.2 := by
  rcases mem_gluedSet.1 hp with ⟨x, hx, rfl⟩ | ⟨g', y, hy, rfl⟩
  · have hxg := hT.model.shift_mem g⁻¹ x hx
    rw [hT.map_slotMap x hx, ← hT.model.map_shift _ _ hx]
    simp only [slotMap]
    by_cases h0 : q (shift g⁻¹ x) = 0
    · rw [h0, zero_mul]
      by_contra h1
      have := hT.q_eq_one _ hxg (hφ _ h1).2
      rw [h0] at this
      exact zero_ne_one this
    · obtain ⟨h2, h3⟩ := hT.h_eq _ hxg h0
      rw [h3, S.extend_e _ h2]
      by_cases h1 : φ (T (shift g⁻¹ x)) = 0
      · rw [h1, mul_zero]
      · rw [hT.q_eq_one _ hxg (hφ _ h1).2, one_mul]
  · have hyt := S.hull_subset hy
    rw [hT.map_patch _ _ hy, smul_smul, shift_apply]
    by_cases hk : g'⁻¹ * g ∈ S.H
    · have hk' : (g'⁻¹ * g)⁻¹ = g⁻¹ * g' := by simp
      have hk'' := S.H.inv_mem hk
      rw [S.patch_of_mem hk, one_mul, S.extend_of_mem _ (S.σ_mem_target hk'' hyt),
        S.symm_σ hk'' hyt, hk']
    · rw [S.patch_of_notMem hk]
      simp only [Prod.snd_zero, Prod.fst_zero, zero_mul]
      by_contra h1
      refine hk ?_
      have := S.H.inv_mem (S.mem_H _ _ (S.e.map_target hyt) (hφ _ h1).1)
      simpa using this

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

theorem limit_inv_smul [CompactSpace X] (hT : IsGlued S P T μ r q h T') {φ : X → ℝ}
    (hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (hφt : tsupport φ ⊆ S.e.source)
    (hφ : ∀ z, φ z ≠ 0 → μ z = 1) (g : G) :
    IsPLLimitOn (gluedSet S P r q h) fun p => φ (g⁻¹ • T' p) := by
  have hQ := hT.isCompactPolyhedron_gluedSet
  let c₁ : (G → (G → W) × ℝ × E) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
    ((ContinuousLinearMap.snd ℝ (G → W) (ℝ × E)).comp (ContinuousLinearMap.proj g))
  let c₂ : (G → (G → W) × ℝ × E) →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
    ((ContinuousLinearMap.snd ℝ (G → W) (ℝ × E)).comp (ContinuousLinearMap.proj g))
  have h1 : IsPLLimitOn (gluedSet S P r q h) fun p => c₁ p * S.extend φ (c₂ p) := by
    refine IsPLLimitOn.mul hQ (IsPLLimitOn.of_isPLOn (MW.LinearFrame.Cap.isPLOn_clm c₁ _)) ?_
    refine (IsPLLimitOn.of_isPLOn (MW.LinearFrame.Cap.isPLOn_clm c₂ _)).contDiff_comp hQ ?_
    exact_mod_cast contDiff_infty.1 (S.contDiff_extend hφs hφt) 2
  exact h1.congr fun p hp => hT.apply_inv_smul_eq
    (fun z hz => ⟨hφt (subset_tsupport φ hz), hφ z hz⟩) g hp

/-- A map on the model, read in the larger space. -/
theorem isPLOn_comp_invFunOn (hT : IsGlued S P T μ r q h T') :
    TauCeti.IsPLOn (Function.invFunOn (slotMap r q h) P) (slotMap r q h '' P) :=
  isPLOn_invFunOn hT.model.poly (hT.toSlots.isPLOn_slotMap hT.model)
    (hT.toSlots.injOn_slotMap hT.model)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem map_eq_invFunOn (hT : IsGlued S P T μ r q h T') {p : G → (G → W) × ℝ × E}
    (hp : p ∈ slotMap r q h '' P) : T' p = T (Function.invFunOn (slotMap r q h) P p) := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [hT.map_slotMap x hx, (hT.toSlots.injOn_slotMap hT.model).leftInvOn_invFunOn hx]

/-- Smooth functions pull back to limits of PL maps on the glued polyhedron. -/
theorem limit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z)
    (hT : IsGlued S P T μ r q h T') {O : Set X} (hO : IsOpen O) (hSO : S.cap ⊆ O)
    (hOs : O ⊆ S.e.source) (hOμ : ∀ z ∈ O, μ z = 1) {θ : X → ℝ}
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) : IsPLLimitOn (gluedSet S P r q h) (θ ∘ T') := by
  classical
  have hQ := hT.isCompactPolyhedron_gluedSet
  have hbot : ∀ A : Set X, ∀ k ∈ (⊥ : Subgroup G), ∀ z ∈ A, k • z ∈ A := fun A k hk z hz => by
    rwa [Subgroup.mem_bot.1 hk, one_smul]
  obtain ⟨ν, hν, -, -, hν1, hνO⟩ := SliceDatum.exists_cutoff hG (⊥ : Subgroup G)
    S.isCompact_cap.isClosed hO hSO (hbot _) (hbot _)
  obtain ⟨O', hO', hSO', hO'ν⟩ := eventually_nhdsSet_iff_exists.1 hν1
  obtain ⟨κ, hκ, -, -, hκ1, hκO⟩ := SliceDatum.exists_cutoff hG (⊥ : Subgroup G)
    S.isCompact_cap.isClosed hO' hSO' (hbot _) (hbot _)
  have hνμ : ∀ z, ν z ≠ 0 → μ z = 1 := fun z hz => hOμ z (hνO (subset_tsupport ν hz))
  -- the part of `θ` near the polytopes, by induction over the group
  have hnear : ∀ A : Finset G, IsPLLimitOn (gluedSet S P r q h) (fun p =>
        ∏ g ∈ A, (1 - ν (g⁻¹ • T' p))) ∧
      IsPLLimitOn (gluedSet S P r q h) (fun p =>
        θ (T' p) * (1 - ∏ g ∈ A, (1 - ν (g⁻¹ • T' p)))) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa using ⟨IsPLLimitOn.const 1, IsPLLimitOn.const 0⟩
    | insert a A ha ih =>
      have h1 := hT.limit_inv_smul hν (hνO.trans hOs) hνμ a
      have h2 := hT.limit_inv_smul (φ := fun z => ν z * θ (a • z)) (hν.mul (hθ.comp (hG a)))
        ((closure_mono (Function.support_mul_subset_left _ _)).trans (hνO.trans hOs))
        (fun z hz => hνμ z (left_ne_zero_of_mul hz)) a
      refine ⟨(((IsPLLimitOn.const 1).sub h1).mul hQ ih.1).congr fun p _ => ?_,
        ((h2.mul hQ ih.1).add ih.2).congr fun p _ => ?_⟩
      · simp only [Finset.prod_insert ha]
      · simp only [Finset.prod_insert ha, smul_inv_smul]
        ring
  -- the other part of `θ` vanishes near the polytopes
  have hfar : IsPLLimitOn (gluedSet S P r q h) (fun p =>
      θ (T' p) * ∏ g : G, (1 - ν (g⁻¹ • T' p))) := by
    choose k hk hksmall using fun g : G => hT.limit_inv_smul hκ (hκO.trans (fun z hz => by
      by_contra hzs
      have h1 : ν z = 0 := by
        by_contra h1
        exact hzs (hOs (hνO (subset_tsupport ν h1)))
      rw [hO'ν z hz] at h1
      exact one_ne_zero h1))
      (fun z hz => hνμ z (by rw [hO'ν z (hκO (subset_tsupport κ hz))]; exact one_ne_zero)) g
      (1 / 4) (by norm_num)
    have hk' : ∀ g, ∀ p ∈ gluedSet S P r q h, |k g p - κ (g⁻¹ • T' p)| ≤ 1 / 4 :=
      fun g p hp => (hksmall g p hp).1
    let m : (G → (G → W) × ℝ × E) → ℝ := fun p =>
      Finset.univ.sup' ⟨(1 : G), Finset.mem_univ _⟩ fun g => k g p
    have hm : TauCeti.IsPLOn m (gluedSet S P r q h) := isPLOn_finset_sup' _ fun g _ => hk g
    have hσ : TauCeti.IsPLOn (fun p => max 0 (3 - m p * 4)) (gluedSet S P r q h) :=
      MW.LinearFrame.Cap.isPLOn_max (MW.LinearFrame.Cap.isPLOn_const 0 _)
        (MW.LinearFrame.Cap.isPLOn_sub (MW.LinearFrame.Cap.isPLOn_const 3 _)
          (MW.LinearFrame.Cap.isPLOn_smul_const hm 4))
    have hθ₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun z => θ z * ∏ g : G, (1 - ν (g⁻¹ • z)) :=
      hθ.mul (contMDiff_finsetProd fun g _ => contMDiff_const.sub (hν.comp (hG g⁻¹)))
    have hA : IsPLLimitOn (slotMap r q h '' P) (fun p =>
        θ (T' p) * ∏ g : G, (1 - ν (g⁻¹ • T' p))) := by
      refine ((hT.model.limit _ hθ₂).comp_isPLOn
        (hT.model.poly.image (hT.toSlots.isPLOn_slotMap hT.model)) hT.isPLOn_comp_invFunOn
        (surjOn_image _ _).mapsTo_invFunOn).congr fun p hp => ?_
      simp only [Function.comp_apply, hT.map_eq_invFunOn hp]
    refine hA.extend_zero (hT.model.poly.image (hT.toSlots.isPLOn_slotMap hT.model))
      isCompactPolyhedron_patches ?_ hσ (fun p _ => le_max_left _ _) ?_ ?_
    · intro p hp
      obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.1 hp
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ g) ?_)
      rw [hT.map_patch _ _ hy, inv_smul_smul, hO'ν _ (hSO' ⟨y, hy, rfl⟩), sub_self]
    · intro p hp
      have hp' : p ∈ gluedSet S P r q h := Or.inr hp
      obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.1 hp
      refine max_eq_left ?_
      have h1 := hk' g _ hp'
      rw [hT.map_patch _ _ hy, inv_smul_smul, hκ1.self_of_nhdsSet _ ⟨y, hy, rfl⟩] at h1
      have h2 : k g (shift g (S.patch W y)) ≤ m (shift g (S.patch W y)) :=
        Finset.le_sup' (fun g' => k g' (shift g (S.patch W y))) (Finset.mem_univ g)
      have h3 := (abs_le.1 h1).1
      linarith
    · intro p hp hσp
      have h1 : 1 / 2 < m p := by
        have := (le_max_right _ _).trans_lt hσp
        linarith
      obtain ⟨g, -, hg⟩ := (Finset.lt_sup'_iff _).1 h1
      have h2 := (abs_le.1 (hk' g p (Or.inl hp))).2
      have h3 : κ (g⁻¹ • T' p) ≠ 0 := by
        intro h3
        rw [h3] at h2
        linarith
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ g) ?_)
      rw [hO'ν _ (hκO (subset_tsupport κ h3)), sub_self]
  refine ((hnear Finset.univ).2.add hfar).congr fun p _ => ?_
  simp only [Function.comp_apply]
  ring

/-- The given function pulls back to a PL function on the glued polyhedron. -/
theorem height (hf : ∀ (g : G) (z : X), f (g • z) = f z) (hT : IsGlued S P T μ r q h T') :
    TauCeti.IsPLOn (f ∘ T') (gluedSet S P r q h) := by
  refine TopComb.isPLOn_union (hT.model.poly.image (hT.toSlots.isPLOn_slotMap hT.model))
    isCompactPolyhedron_patches ?_ (isPLOn_iUnion (fun g =>
      (isCompactPolyhedron_convexHull_finset S.verts).image (isPLOn_shift_patch g _)) fun g => ?_)
  · refine (hT.model.height.comp hT.isPLOn_comp_invFunOn
      (surjOn_image _ _).mapsTo_invFunOn).congr fun p hp => ?_
    simp only [Function.comp_apply, hT.map_eq_invFunOn hp]
  · let c₂ : (G → (G → W) × ℝ × E) →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
      ((ContinuousLinearMap.snd ℝ (G → W) (ℝ × E)).comp (ContinuousLinearMap.proj g))
    refine (MW.LinearFrame.Cap.isPLOn_add (MW.LinearFrame.Cap.isPLOn_clm (S.L.comp c₂) _)
      (MW.LinearFrame.Cap.isPLOn_const S.b _)).congr ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : c₂ (shift g (S.patch W y)) = y := by
      change (shift g (S.patch W y) g).2.2 = y
      rw [S.shift_patch_self]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, h1]
    rw [hT.map_patch _ _ hy, hf, S.height _ (S.e.map_target (S.hull_subset hy)),
      S.e.right_inv (S.hull_subset hy)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- A point of the glued polyhedron whose image lies near a translate of the polytope is given by
the chart. -/
theorem eq_shift_patch (hT : IsGlued S P T μ r q h T') {p : G → (G → W) × ℝ × E}
    (hp : p ∈ gluedSet S P r q h) {g : G} (hg : μ (g⁻¹ • T' p) = 1)
    (hs : g⁻¹ • T' p ∈ S.e.source) : p = shift g (S.patch W (S.e (g⁻¹ • T' p))) := by
  rcases mem_gluedSet.1 hp with ⟨x, hx, rfl⟩ | ⟨g', y, hy, rfl⟩
  · rw [hT.map_slotMap x hx] at hg hs ⊢
    exact hT.toSlots.slotMap_eq hT.model hT.invariant hx hg
  · rw [hT.map_patch _ _ hy, smul_smul] at hs ⊢
    have hyt := S.hull_subset hy
    have hk := S.mem_H _ _ (S.e.map_target hyt) hs
    rw [S.e_smul _ hk _ (S.e.map_target hyt), S.e.right_inv hyt, S.patch_σ hk, shift_shift]
    simp

/-- Distances in the glued polyhedron are bounded by the increments of finitely many smooth
functions. -/
theorem anti [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z)
    (hT : IsGlued S P T μ r q h T') {O : Set X} (hO : IsOpen O) (hSO : S.cap ⊆ O)
    (hOs : O ⊆ S.e.source) (hOμ : ∀ z ∈ O, μ z = 1) :
    ∃ l : List (X → ℝ), (∀ θ ∈ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) ∧
      ∀ p ∈ gluedSet S P r q h, ∀ p' ∈ gluedSet S P r q h, ‖p - p'‖ ≤ gauge l (T' p) (T' p') := by
  have hbot : ∀ A : Set X, ∀ k ∈ (⊥ : Subgroup G), ∀ z ∈ A, k • z ∈ A := fun A k hk z hz => by
    rwa [Subgroup.mem_bot.1 hk, one_smul]
  obtain ⟨ν, hν, -, -, hν1, hνO⟩ := SliceDatum.exists_cutoff hG (⊥ : Subgroup G)
    S.isCompact_cap.isClosed hO hSO (hbot _) (hbot _)
  have hKs : tsupport ν ⊆ S.e.source := hνO.trans hOs
  obtain ⟨χ, hχ, -, -, hχ1, hχs⟩ := SliceDatum.exists_cutoff hG (⊥ : Subgroup G)
    (isClosed_tsupport ν) S.e.open_source hKs (hbot _) (hbot _)
  have hνc : ∀ z ∈ S.cap, ν z = 1 := fun z hz => hν1.self_of_nhdsSet z hz
  have hχν : ∀ z, ν z ≠ 0 → χ z = 1 := fun z hz =>
    hχ1.self_of_nhdsSet z (subset_tsupport ν hz)
  -- constants
  obtain ⟨CJ, hCJ1, hCJ⟩ := (hT.toSlots.isPLOn_slotMap hT.model).exists_smallOn hT.model.poly
  obtain ⟨D, hD⟩ := hT.isCompactPolyhedron_gluedSet.isCompact.exists_bound_of_continuousOn
    continuousOn_id
  have hD' : ∀ p ∈ gluedSet S P r q h, ∀ p' ∈ gluedSet S P r q h, ‖p - p'‖ ≤ 2 * |D| :=
    fun p hp p' hp' => (norm_sub_le _ _).trans (by
      have h1 : ‖p‖ ≤ D := hD p hp
      have h2 : ‖p'‖ ≤ D := hD p' hp'
      linarith [le_abs_self D])
  set Cδ : ℝ := ∑ a, ‖S.σ a‖
  have hCδ : 0 ≤ Cδ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let Θ₁ : X → G → E := fun z g => Cδ • S.localCoord χ (g⁻¹ • z)
  let Θ₂ : X → G → ℝ := fun z g => 2 * |D| * ν (g⁻¹ • z)
  have hconst : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun _ : X => Cδ := contMDiff_const
  have hΘ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G → E) ∞ Θ₁ := contMDiff_pi_module_iff.2 fun g =>
    hconst.smul ((S.contMDiff_localCoord hχ hχs).comp (hG g⁻¹))
  have hΘ₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G → ℝ) ∞ Θ₂ := contMDiff_pi_module_iff.2 fun g =>
    contMDiff_const.mul (hν.comp (hG g⁻¹))
  obtain ⟨l₀, hl₀, hb₀⟩ := hT.model.anti
  obtain ⟨l₁, hl₁, hb₁⟩ := exists_gauge_vector hΘ₁
  obtain ⟨l₂, hl₂, hb₂⟩ := exists_gauge_vector hΘ₂
  have hscale : ∀ z t, gauge (l₀.map fun θ z => CJ * θ z) z t = CJ * gauge l₀ z t := by
    intro z t
    clear * - hCJ1
    induction l₀ with
    | nil => simp
    | cons θ l ih =>
      simp only [List.map_cons, gauge_cons, ih, mul_add, ← mul_sub, abs_mul,
        abs_of_pos (one_pos.trans_le hCJ1)]
  -- pairs with one point in a polytope
  have hpatch : ∀ g : G, ∀ y ∈ S.hull, ∀ p' ∈ gluedSet S P r q h,
      ‖shift g (S.patch W y) - p'‖ ≤ gauge l₁ (g • S.e.symm y) (T' p') +
        gauge l₂ (g • S.e.symm y) (T' p') := by
    intro g y hy p' hp'
    have hyt := S.hull_subset hy
    have hcap : S.e.symm y ∈ S.cap := ⟨y, hy, rfl⟩
    by_cases h0 : ν (g⁻¹ • T' p') = 0
    · refine le_add_of_nonneg_of_le (gauge_nonneg _ _ _) (le_trans ?_ (hb₂ _ _))
      refine le_trans ?_ (norm_le_pi_norm _ g)
      simp only [Θ₂, Pi.sub_apply]
      rw [inv_smul_smul, hνc _ hcap, h0, mul_one, mul_zero, sub_zero,
        Real.norm_of_nonneg (by positivity)]
      exact hD' _ (mem_gluedSet.2 (Or.inr ⟨g, y, hy, rfl⟩)) _ hp'
    · refine le_add_of_le_of_nonneg (le_trans ?_ (hb₁ _ _)) (gauge_nonneg _ _ _)
      refine le_trans ?_ (norm_le_pi_norm _ g)
      have hs := hKs (subset_tsupport ν h0)
      have h1 := hT.eq_shift_patch hp' (hOμ _ (hνO (subset_tsupport ν h0))) hs
      conv_lhs => rw [h1]
      refine (norm_shift_sub_le _ _ _).trans ((S.norm_patch_sub_le _ _).trans ?_)
      simp only [Θ₁, Pi.sub_apply]
      rw [inv_smul_smul, S.localCoord_of_eq_one (S.cap_subset hcap)
        (hχν _ (by rw [hνc _ hcap]; exact one_ne_zero)), S.localCoord_of_eq_one hs (hχν _ h0),
        ← smul_sub, norm_smul, Real.norm_of_nonneg hCδ, S.e.right_inv hyt]
  refine ⟨l₀.map (fun θ z => CJ * θ z) ++ (l₁ ++ l₂), ?_, fun p hp p' hp' => ?_⟩
  · intro θ hθ
    rcases List.mem_append.1 hθ with hθ | hθ
    · obtain ⟨η, hη, rfl⟩ := List.mem_map.1 hθ
      exact contMDiff_const.mul (hl₀ η hη)
    · rcases List.mem_append.1 hθ with hθ | hθ
      · exact hl₁ θ hθ
      · exact hl₂ θ hθ
  · rw [gauge_append, gauge_append, hscale]
    have h0 : 0 ≤ CJ * gauge l₀ (T' p) (T' p') :=
      mul_nonneg (by linarith) (gauge_nonneg _ _ _)
    have h12 := add_nonneg (gauge_nonneg l₁ (T' p) (T' p')) (gauge_nonneg l₂ (T' p) (T' p'))
    rcases mem_gluedSet.1 hp with ⟨x, hx, rfl⟩ | ⟨g, y, hy, rfl⟩
    · rcases mem_gluedSet.1 hp' with ⟨x', hx', rfl⟩ | ⟨g, y, hy, rfl⟩
      · rw [hT.map_slotMap x hx, hT.map_slotMap x' hx'] at h12 ⊢
        refine le_add_of_le_of_nonneg (((hCJ x hx).2 x' hx').trans ?_) h12
        gcongr
        exact hb₀ x hx x' hx'
      · refine le_add_of_nonneg_of_le h0 ?_
        have := hpatch g y hy _ hp
        rwa [← hT.map_patch g y hy, norm_sub_rev, gauge_comm l₁, gauge_comm l₂] at this
    · refine le_add_of_nonneg_of_le h0 ?_
      have := hpatch g y hy _ hp'
      rwa [← hT.map_patch g y hy] at this

end IsGlued

/-- **Attaching the polytopes.** Let `(P, T)` be a model, and `S` a slice datum such that `e ∘ T`
agrees with a PL map at the points with image in a neighbourhood `N` of the polytope of `S`. There
is a model whose image is the union of the image of `T` with the translates of the polytope. -/
theorem IsModel.exists_attach [Fintype G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z) {f : X → ℝ}
    (hf : ∀ (g : G) (z : X), f (g • z) = f z) {P : Set (G → W)} {T : (G → W) → X}
    (hM : IsModel E f P T) (S : SliceDatum G E f) {s : (G → W) → E} (hs : TauCeti.IsPLOn s P)
    {N : Set X} (hN : IsOpen N) (hSN : S.cap ⊆ N) (hNs : N ⊆ S.e.source)
    (hsN : ∀ x ∈ P, T x ∈ N → s x = S.e (T x)) :
    ∃ (P' : Set (G → (G → W) × ℝ × E)) (T' : (G → (G → W) × ℝ × E) → X), IsModel E f P' T' ∧
      T '' P ⊆ T' '' P' ∧ ∀ g : G, ∀ z ∈ S.cap, g • z ∈ T' '' P' := by
  -- an invariant neighbourhood of the polytope
  let N' : Set X := ⋂ k ∈ elems S.H, (fun z => k • z) ⁻¹' N
  have hN' : IsOpen N' := isOpen_biInter_finset fun k _ => hN.preimage (hG k).continuous
  have hN'N : N' ⊆ N := fun z hz => by
    simpa using mem_iInter₂.1 hz 1 (mem_elems.2 S.H.one_mem)
  obtain ⟨μ, hμ, -, hμH, hμ1, hμs⟩ := SliceDatum.exists_cutoff hG S.H S.isCompact_cap.isClosed hN'
    (fun z hz => mem_iInter₂.2 fun k hk => hSN (S.smul_mem_cap (mem_elems.1 hk) hz))
    (fun k hk z hz => S.smul_mem_cap hk hz) (fun k hk z hz => mem_iInter₂.2 fun k' hk' => by
      have := mem_iInter₂.1 hz (k' * k) (mem_elems.2 (S.H.mul_mem (mem_elems.1 hk') hk))
      simpa [smul_smul] using this)
  obtain ⟨r, q, h, hslots⟩ := Slots.exists_slots hM hμ hNs (hμs.trans hN'N) hs hsN
  obtain ⟨T', hT⟩ := IsGlued.exists_isGlued hM hslots hμH
  obtain ⟨O, hO, hSO, hOμ⟩ := eventually_nhdsSet_iff_exists.1 hμ1
  have hOs : O ⊆ S.e.source := fun z hz => hNs (hN'N (hμs (subset_tsupport μ (by
    rw [Function.mem_support, hOμ z hz]; exact one_ne_zero))))
  refine ⟨gluedSet S P r q h, T', ⟨hT.isCompactPolyhedron_gluedSet,
    fun g p hp => hT.shift_mem_gluedSet g hp, fun g p hp => hT.map_shift g hp,
    fun θ hθ => hT.limit hG hO hSO hOs hOμ hθ, hT.anti hG hO hSO hOs hOμ, hT.height hf⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, IsGlued.mem_gluedSet.2 (Or.inl ⟨x, hx, rfl⟩), hT.map_slotMap x hx⟩
  · rintro g _ ⟨y, hy, rfl⟩
    exact ⟨_, IsGlued.mem_gluedSet.2 (Or.inr ⟨g, y, hy, rfl⟩), hT.map_patch g y hy⟩

end TopComb.EquivariantTriangulation
