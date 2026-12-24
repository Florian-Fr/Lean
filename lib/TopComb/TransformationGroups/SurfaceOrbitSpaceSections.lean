module

public import TopComb.Cech.TorsorDescent
public import TopComb.Manifold.TopologicalSurface.Double
public import TopComb.TransformationGroups.PrincipalOrientation
public import TopComb.TransformationGroups.SurfaceOrbitSpaceLoops

@[expose] public section

/-!
# Sections of principal bundles over tubes

Let a connected compact Lie group `G` act locally smoothly on `M`, and let `t` be a principal bundle
over `M` with a discrete abelian group. We construct sections of `t` over the preimages of
neighbourhoods of points of `M/G`.

* `TopComb.exists_section_of_loops`: near an orbit `G(x)` such that the monodromy along the loops
  `s ↦ g(s) x` is trivial.
* `TopComb.exists_section_of_mem_manifoldBoundary`: near the points of the boundary of a
  two-dimensional orbit space, if there are sections near the orbits in the interior and the
  principal points of small open sets are connected.
-/

noncomputable section

open Set Filter Topology MulAction Function Module
open scoped unitInterval

namespace TopComb

open Cech

section Extension

variable {A X : Type*} [AddCommGroup A] [TopologicalSpace X]

/-- **Extension of sections** of a principal bundle: let `W` be open and let `D` be a set such that
every point has small open neighbourhoods `V` with `V ∩ D` connected. If there is a section over the
points of `W ∩ D`, then there is a section over `W`. -/
theorem exists_isTorsorSection_of_isConnected_inter {t : X → X → A} (ht : IsTorsorData univ t)
    {D W : Set X} (hD : ∀ x, ∀ N ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ IsConnected (V ∩ D))
    (hW : IsOpen W) {m : X → A} (hm : IsTorsorSection (W ∩ D) t m) :
    ∃ m', IsTorsorSection W t m' := by
  have key : ∀ x, ∃ (V : Set X) (c : A), x ∈ W → (IsOpen V ∧ x ∈ V) ∧
      (∀ y ∈ V, ∀ᶠ z in 𝓝 y, t x z - t y z = t x y - t y y) ∧
        ∀ w ∈ V ∩ D, t x w + m w = c := fun x => by
    by_cases hx : x ∈ W
    · obtain ⟨V, hV, hxV, hVN, hVc⟩ := hD x _ (inter_mem (hW.mem_nhds hx) (ht x (mem_univ x)))
      obtain ⟨w₀, hw₀⟩ := hVc.nonempty
      refine ⟨V, t x w₀ + m w₀, fun _ => ⟨⟨hV, hxV⟩, fun y hy => (hVN hy).2, fun w hw => ?_⟩⟩
      refine eq_of_eventually_eq hVc.isPreconnected (f := fun w => t x w + m w) (fun z hz => ?_)
        hw₀ hw
      refine mem_nhdsWithin_of_mem_nhds ?_
      filter_upwards [(hVN hz.1).2, hm z ⟨(hVN hz.1).1, hz.2⟩] with z' h1 h2
      linear_combination (norm := module) h1 + h2
    · exact ⟨∅, 0, fun h => absurd h hx⟩
  choose V c hV using key
  refine ⟨fun y => c y - t y y, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hV x hx
  have key : ∀ y ∈ V x, y ∈ W → t x y + (c y - t y y) = c x := fun y hy hyW => by
    obtain ⟨h1', -, h3'⟩ := hV y hyW
    obtain ⟨U, -, -, hUN, ⟨w, hw⟩, -⟩ := hD y _ (inter_mem (h1'.1.mem_nhds h1'.2)
      (inter_mem (h1.1.mem_nhds hy) (h2 y hy)))
    have h4 := h3 w ⟨(hUN hw.1).2.1, hw.2⟩
    have h5 := h3' w ⟨(hUN hw.1).1, hw.2⟩
    have h6 : t x w - t y w = t x y - t y y := (hUN hw.1).2.2
    linear_combination (norm := module) h4 - h5 - h6
  filter_upwards [h1.1.mem_nhds h1.2, hW.mem_nhds hx] with y hy hyW
  rw [key y hy hyW, key x h1.2 hx]

end Extension

section Tube

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]
  [LocallyPathConnectedSpace G] [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
  {A : Type} [AddCommGroup A]

/-- **Sections near an orbit.** If the monodromy of a principal bundle along the loops
`s ↦ g(s) x` in the orbit `G(x)` is trivial, then there is a section over a tube of the orbit. -/
theorem exists_section_of_loops (hM : IsLocallySmooth G M) {t : M → M → A}
    (ht : IsTorsorData univ t) {x : M} (h : ∀ {a : G} (g : Path (1 : G) a) (ha : a • x = x),
      monodromy t (orbitLoop g ha) = 0) :
    ∃ N ∈ 𝓝 (Quotient.mk (orbitRel G M) x), ∃ m,
      IsTorsorSection (Quotient.mk (orbitRel G M) ⁻¹' N) t m := by
  obtain ⟨S, hS, m, ρ, e, hρ, he⟩ := hM x
  set v₀ := e ⟨x, hS.mem⟩
  have hv₀ : (e.symm v₀ : M) = x := by simp [v₀]
  let F : G × EuclideanSpace ℝ (Fin m) → M := fun p => p.1 • (e.symm p.2 : M)
  have hF : Continuous F := by fun_prop
  have hFo : IsOpenMap F :=
    hS.isOpenMap_smul.comp ((Homeomorph.refl G).prodCongr e.symm).isOpenMap
  -- a section over `G × ℝᵐ`
  have htF : IsTorsorData univ fun p q => t (F p) (F q) := ht.comp hF
  have hzero : ∀ {a : G} (_ : a • x = x) (γ : Path ((1 : G), v₀) (a, v₀)),
      monodromy (fun p q => t (F p) (F q)) γ = 0 := fun {a} ha γ => by
    let g : Path (1 : G) a := γ.map continuous_fst
    have h1 : γ.Homotopic (g.prod (Path.refl v₀)) := by
      obtain ⟨h2⟩ := SimplyConnectedSpace.paths_homotopic (γ.map continuous_snd) (Path.refl v₀)
      exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl g) h2⟩
    rw [htF.monodromy_eq_of_homotopic h1]
    obtain ⟨n, hn⟩ := ht.exists_isSectionAlong (orbitLoop g ha).continuous
    rw [← h g ha, monodromy_eq hn]
    refine monodromy_eq fun s hs => ?_
    simpa [F, hv₀, orbitLoop] using hn s hs
  obtain ⟨m', hm'⟩ := htF.exists_isTorsorSection ((1 : G), v₀) (hzero (one_smul G x))
  -- it is constant on the fibres
  have hdeck : ∀ (a : stabilizer G x) (p : G × EuclideanSpace ℝ (Fin m)),
      m' (p.1 * (a : G)⁻¹, orthogonalOp ρ a p.2) = m' p := fun a p => by
    have h1 : ∀ v, (e.symm (orthogonalOp ρ a v) : M) = (a : G) • (e.symm v : M) := he a
    have ha : orthogonalOp ρ a v₀ = v₀ :=
      e.symm.injective (Subtype.ext ((h1 v₀).trans (by rw [hv₀]; exact a.2)))
    let D : G × EuclideanSpace ℝ (Fin m) → G × EuclideanSpace ℝ (Fin m) := fun p =>
      (p.1 * (a : G)⁻¹, orthogonalOp ρ a p.2)
    have h2 := IsSectionAlong.comp (f := F) (n := m') hm' (g := D) (by fun_prop)
    rw [show F ∘ D = F from funext fun p => by simp [F, D, h1, mul_smul]] at h2
    have h3 := h2.sub_eq (n' := m') hm' p (1, v₀)
    have h4 := (monodromy_eq_sub hm' (PathConnectedSpace.somePath ((1 : G), v₀)
      ((a : G)⁻¹, v₀))).symm.trans (hzero (inv_mem a.2) _)
    simp only [comp_apply, D, one_mul, ha] at h3
    rwa [h4, sub_eq_zero] at h3
  have hfib : ∀ p q, F p = F q → m' p = m' q := fun p q hpq => by
    have h1 : (q.1⁻¹ * p.1) • (e.symm p.2 : M) = e.symm q.2 := by
      rw [mul_smul, inv_smul_eq_iff]; exact hpq
    have h2 := hS.mem_stabilizer (e.symm p.2).2 (h1 ▸ (e.symm q.2).2)
    rw [← hdeck ⟨_, h2⟩ p]
    congr 1
    refine Prod.ext (by simp) (e.symm.injective (Subtype.ext ((he _ _).trans h1)))
  refine ⟨Quotient.mk _ '' range F,
    (isOpenMap_quotient_mk'_mul _ hFo.isOpen_range).mem_nhds ⟨x, ⟨(1, v₀), by simp [F, hv₀]⟩, rfl⟩,
    extend F m' 0, fun y hy => ?_⟩
  obtain ⟨p, rfl⟩ : y ∈ range F := by
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hy
    obtain ⟨g, hg⟩ : ∃ g : G, g • F p = y := Quotient.exact hp.symm
    exact ⟨(g * p.1, p.2), by rw [← hg]; exact mul_smul _ _ _⟩
  have hext : ∀ q, extend F m' 0 (F q) = m' q := fun q =>
    FactorsThrough.extend_apply (fun _ _ => hfib _ _) _ _
  refine hFo.nhds_le p (mem_map.2 ?_)
  filter_upwards [hm' p (mem_univ p)] with q hq
  change _ + extend F m' 0 (F q) = _ + extend F m' 0 (F p)
  rw [hext, hext, hq]

end Tube

section Boundary

variable {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
  [ContinuousConstSMul G M] {A : Type*} [AddCommGroup A]

/-- **Sections near boundary points** of a two-dimensional orbit space `M/G` of an action of a
connected group: let a principal bundle over `M` have sections near the orbits in the interior of
`M/G`, and let `P` be a set of points over the interior such that every point of `M` has small open
neighbourhoods `V` with `V ∩ P` connected. Then it has a section over the preimage of a
neighbourhood of every boundary point. -/
theorem exists_section_of_mem_manifoldBoundary (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hX : IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) 1) {t : M → M → A}
    (ht : IsTorsorData univ t)
    (hloc : ∀ q ∉ manifoldBoundary (orbitRel.Quotient G M) 1, ∃ N ∈ 𝓝 q, ∃ m,
      IsTorsorSection (Quotient.mk (orbitRel G M) ⁻¹' N) t m)
    {P : Set M} (hP : ∀ x ∈ P, Quotient.mk _ x ∉ manifoldBoundary (orbitRel.Quotient G M) 1)
    (hPc : ∀ x, ∀ N ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ IsConnected (V ∩ P))
    {q : orbitRel.Quotient G M} (hq : q ∈ manifoldBoundary (orbitRel.Quotient G M) 1) :
    ∃ N ∈ 𝓝 q, ∃ m, IsTorsorSection (Quotient.mk (orbitRel G M) ⁻¹' N) t m := by
  have hπ : Continuous (Quotient.mk (orbitRel G M)) := continuous_quotient_mk'
  have hπo : IsOpenMap (Quotient.mk (orbitRel G M)) := isOpenMap_quotient_mk'_mul
  obtain ⟨k, hk, hk0, hkB⟩ := Surface.exists_boundaryChart hX hq
  obtain ⟨t', θ, ht', hθ⟩ := exists_descent hπ hπo Quotient.mk_surjective (fun q => by
    induction q using Quotient.inductionOn with | h x => ?_
    convert horb x using 1
    ext y
    exact Quotient.eq) (t := t) (S := (manifoldBoundary (orbitRel.Quotient G M) 1)ᶜ) hloc
  -- a section of the descended bundle over the open half-disk
  let Z : Set ℂ := {z | z.im < 0}
  have hZ : Convex ℝ Z := (convex_Iio 0).linear_preimage Complex.imLm
  have : ContractibleSpace Z := hZ.contractibleSpace ⟨-Complex.I, by simp [Z]⟩
  have : LocallyPathConnectedSpace Z :=
    (isOpen_lt Complex.continuous_im continuous_const).locallyPathConnectedSpace
  let j : Z → Surface.LowerHalf := fun z => ⟨z, (show (z : ℂ).im < 0 from z.2).le⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
    convert (isOpen_lt Complex.continuous_im continuous_const).preimage
      (continuous_subtype_val (p := fun z : ℂ => z.im ≤ 0)) using 1
    exact ext fun z => ⟨fun ⟨z', h⟩ => h ▸ z'.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩
  let f : Z → orbitRel.Quotient G M := k ∘ j
  have hf : IsOpenEmbedding f := hk.comp hj
  have hfB : ∀ z, f z ∉ manifoldBoundary (orbitRel.Quotient G M) 1 := fun z h =>
    z.2.ne ((hkB _).1 h)
  obtain ⟨n, hn⟩ := trivialTorsorsOn_univ_of_simplyConnected A Z _
    ((ht'.comp hf.continuous).mono fun z _ => hfB z)
  have hm : IsTorsorSection (Quotient.mk (orbitRel G M) ⁻¹' range f) t
      fun x => θ x + extend f n 0 (Quotient.mk _ x) := by
    refine hθ continuous_id (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨z, hz⟩ := hx
      exact hz ▸ hfB z
    · obtain ⟨z, hz⟩ := hx
      refine hπ.continuousAt.eventually (p := fun q => t' (Quotient.mk _ x) q + extend f n 0 q =
        t' (Quotient.mk _ x) (Quotient.mk _ x) + extend f n 0 (Quotient.mk _ x)) ?_
      rw [← hz, ← hf.map_nhds_eq, eventually_map]
      filter_upwards [hn z (mem_univ z)] with z' hz'
      rwa [hf.injective.extend_apply, hf.injective.extend_apply]
  -- the extension
  refine ⟨range k, hk.isOpen_range.mem_nhds ⟨_, hk0⟩,
    exists_isTorsorSection_of_isConnected_inter ht hPc (hk.isOpen_range.preimage hπ)
      fun x hx => hm x ?_⟩
  obtain ⟨⟨z, hz⟩, hxP⟩ := hx
  have h1 : (z : ℂ).im ≠ 0 := fun h => hP x hxP (hz ▸ (hkB z).2 h)
  exact ⟨⟨z, lt_of_le_of_ne z.2 h1⟩, hz⟩

end Boundary

end TopComb
