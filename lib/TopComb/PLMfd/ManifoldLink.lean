module

public import TopComb.PLMfd.Link
public import TopComb.PLMfd.SimplexLink
public import TopComb.PLMfd.Manifold

@[expose] public section

/-!
# Links in PL manifolds

The reference is RS 2.21.

## Main results

* `TopComb.faceLink_space_nonempty`: a vertex that is not isolated has a nonempty link.
* `TopComb.PLEquiv.image_mem_nhdsWithin`: PL homeomorphisms carry neighbourhoods to neighbourhoods.
* `TopComb.IsPLManifold.vertexLink`: **in any finite triangulation of a PL `(n+1)`-manifold, the
  link of a vertex is a PL `n`-sphere or a PL `n`-ball.**

## Route

Let `B` be a PL ball neighbourhood of `v`, and transport it to the standard simplex `Δ` by a PL
homeomorphism `f : Δ → B`, with `f p = v`. Triangulate `Δ` by `J`, with `p` a vertex and `f`
affine on simplices. Then:
* the star of `p` in `J` and the model cone of `SimplexLink` are two cone neighbourhoods of `p`
  in `Δ`;
* `f` carries the star of `p` onto a cone neighbourhood of `v` in `M` (affine on each simplex
  through `p`);
* the star of `v` in `K` is another one.
Cone neighbourhood uniqueness (`IsConeNbhd.nonempty_plEquiv`) connects the three links.
-/

noncomputable section

open Set Geometry Filter Topology TauCeti TopComb PreAbstractSimplicialComplex

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **PL homeomorphisms carry neighbourhoods to neighbourhoods.** -/
theorem PLEquiv.image_mem_nhdsWithin {X : Set E} {Y : Set F} (e : PLEquiv X Y) {f : E → F}
    (hfe : ∀ x : X, f x = e.toHomeomorph x) {S : Set E} (hSX : S ⊆ X) {x : E} (hx : x ∈ X)
    (hS : S ∈ 𝓝[X] x) : f '' S ∈ 𝓝[Y] (f x) := by
  have h1 : (Subtype.val ⁻¹' S : Set X) ∈ 𝓝 (⟨x, hx⟩ : X) := by
    rw [mem_nhds_subtype_iff_nhdsWithin, Subtype.image_preimage_coe, inter_eq_right.2 hSX]
    exact hS
  have h2 := e.toHomeomorph.isOpenMap.image_mem_nhds h1
  rw [mem_nhds_subtype_iff_nhdsWithin] at h2
  have himg : Subtype.val '' (e.toHomeomorph '' (Subtype.val ⁻¹' S : Set X)) = f '' S := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, hfe z⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨⟨z, hSX hz⟩, hz, rfl⟩, (hfe ⟨z, hSX hz⟩).symm⟩
  rw [himg, ← hfe ⟨x, hx⟩] at h2
  exact h2

variable [DecidableEq E]

/-- **A vertex that is not isolated has a nonempty link.** -/
theorem faceLink_space_nonempty {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {v : E}
    (hv : v ∈ K.vertices) (hacc : ∀ U ∈ 𝓝[K.space] v, ∃ x ∈ U, x ≠ v) :
    (faceLink K {v}).space.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨x, hx, hxv⟩ := hacc _ (faceStar_mem_nhdsWithin hK hv)
  obtain ⟨ρ, ⟨hρ, hρv⟩, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hx
  have hsub : ρ ⊆ {v} := by
    intro w hw
    by_contra hwv
    have hlk : ({w} : Finset E) ∈ (faceLink K {v}).faces := by
      refine ⟨K.down_closed hρ (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w),
        Finset.disjoint_singleton.2 (by simpa using hwv), K.down_closed hρv ?_ (by simp)⟩
      exact Finset.union_subset_union (Finset.singleton_subset_iff.2 hw) le_rfl
    have : w ∈ (faceLink K {v}).space :=
      SimplicialComplex.mem_space_iff.2 ⟨{w}, hlk, by simp⟩
    rw [hne] at this
    exact this
  have hρeq : ρ = {v} :=
    Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 (by
      obtain ⟨w, hw⟩ := K.nonempty_of_mem_faces hρ
      simpa [Finset.mem_singleton.1 (hsub hw)] using hw))
  rw [hρeq, Finset.coe_singleton, convexHull_singleton] at hxρ
  exact hxv hxρ

omit [DecidableEq E] in
/-- A map affine on a convex set containing `y` and `p` preserves the segment combination. -/
theorem eq_combo_of_eqOn {f : E → F} {A : E →ᴬ[ℝ] F} {C : Set E} (hC : Convex ℝ C)
    (hfA : EqOn f A C) {y p : E} (hy : y ∈ C) (hp : p ∈ C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f (t • y + (1 - t) • p) = t • f y + (1 - t) • f p := by
  have hmem : t • y + (1 - t) • p ∈ C := hC hy hp ht.1 (sub_nonneg.2 ht.2) (by ring)
  rw [hfA hmem, hfA hy, hfA hp]
  have hl : t • y + (1 - t) • p = AffineMap.lineMap p y t := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  rw [hl, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  module

variable [FiniteDimensional ℝ E]

/-- **Links of vertices in PL manifolds** (RS 2.21): in any finite triangulation of a PL
`(n+1)`-manifold, the link of a vertex is a PL `n`-sphere or a PL `n`-ball. -/
theorem IsPLManifold.vertexLink {n : ℕ} {M : Set E} (hM : IsPLManifold (n + 1) M)
    {K : SimplicialComplex ℝ E} (hK : Triangulates K M) {v : E} (hv : v ∈ K.vertices) :
    IsPLSphere n (faceLink K {v}).space ∨ IsPLBallE n (faceLink K {v}).space := by
  classical
  have hvM : v ∈ M := hK.2 ▸ K.vertices_subset_space hv
  obtain ⟨B, hBM, ⟨eB⟩, hBv⟩ := hM.2 v hvM
  -- the standard simplex as a model ball
  set Δ := stdFace (Finset.univ : Finset (Fin (n + 2))) with hΔdef
  have hΔball : IsPLBallE (n + 1) Δ := by
    rw [hΔdef, ← realizedCoords_simplex]
    exact isPLBall_realizedCoords_simplex (by simp)
  obtain ⟨e₀⟩ := hΔball
  let e : PLEquiv Δ B := e₀.symm.trans eB
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hvB : v ∈ B := mem_of_mem_nhdsWithin hvM hBv
  have hgv : g v = (e.toHomeomorph.symm ⟨v, hvB⟩ : Fin (n + 2) → ℝ) := hge ⟨v, hvB⟩
  set p := g v
  have hpΔ : p ∈ Δ := by rw [hgv]; exact Subtype.coe_prop _
  have hfp : f p = v := by
    rw [hfe ⟨p, hpΔ⟩]
    have : (⟨p, hpΔ⟩ : Δ) = e.toHomeomorph.symm ⟨v, hvB⟩ := Subtype.ext hgv
    rw [this, Homeomorph.apply_symm_apply]
  have hfinj : InjOn f Δ := fun x hx y hy h => by
    rw [hfe ⟨x, hx⟩, hfe ⟨y, hy⟩] at h
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext h))
  have hfΔ : MapsTo f Δ B := fun x hx => by rw [hfe ⟨x, hx⟩]; exact Subtype.coe_prop _
  -- triangulate `Δ` with `p` a vertex and `f` affine on simplices
  have hΔpoly : IsCompactPolyhedron Δ := (isCell_stdFace _).isCompactPolyhedron
  have hpoly_p : IsCompactPolyhedron ({p} : Set (Fin (n + 2) → ℝ)) := by
    simpa using isCompactPolyhedron_convexHull_finset ({p} : Finset (Fin (n + 2) → ℝ))
  obtain ⟨J, hJ, hJp, hJA⟩ := hΔpoly.exists_triangulation (ι := Unit) (Y := fun _ => {p})
    (fun _ => hpoly_p) (fun _ => singleton_subset_iff.2 hpΔ) (M := Unit) (f := fun _ => f)
    (fun _ => hf)
  have hpJ : p ∈ J.vertices := by
    have hp' : p ∈ (subcomplexIn J {p}).space := by rw [(hJp ()).2]; rfl
    obtain ⟨ρ, ⟨hρJ, hρp⟩, hpρ⟩ := SimplicialComplex.mem_space_iff.1 hp'
    have hρ : ρ = {p} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun w hw => hρp (subset_convexHull ℝ _ hw)⟩
      obtain ⟨w, hw⟩ := J.nonempty_of_mem_faces hρJ
      have := hρp (subset_convexHull ℝ _ hw)
      rw [mem_singleton_iff] at this
      rwa [← this]
    rw [SimplicialComplex.mem_vertices, ← hρ]
    exact hρJ
  -- `p` and `v` are not isolated
  obtain ⟨q, hqΔ, hqp⟩ : ∃ q ∈ Δ, q ≠ p := by
    by_cases h : Pi.single (0 : Fin (n + 2)) (1 : ℝ) = p
    · refine ⟨Pi.single 1 1, mem_stdFace_iff.2 ⟨fun i => ?_, by simp, by simp⟩, fun h' => ?_⟩
      · rw [Pi.single_apply]; split_ifs <;> norm_num
      · have := congrFun (h'.trans h.symm) 1
        simp at this
    · refine ⟨Pi.single 0 1, mem_stdFace_iff.2 ⟨fun i => ?_, by simp, by simp⟩, h⟩
      rw [Pi.single_apply]; split_ifs <;> norm_num
  have haccΔ : ∀ U ∈ 𝓝[Δ] p, ∃ x ∈ U, x ≠ p := by
    intro U hU
    -- points of the segment from `p` to `q` close to `p`
    have hseg : Tendsto (fun t : ℝ => p + t • (q - p)) (𝓝[>] 0) (𝓝[Δ] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => p + t • (q - p)) (𝓝 0) (𝓝 (p + (0 : ℝ) • (q - p))) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        have : p + t • (q - p) = t • q + (1 - t) • p := by module
        rw [this]
        exact (convex_convexHull ℝ _) hqΔ hpΔ ht.1.le (sub_nonneg.2 ht.2.le) (by ring)
    obtain ⟨t, htU, ht⟩ := ((hseg.eventually (eventually_mem_set.2 hU)).and
      self_mem_nhdsWithin).exists
    refine ⟨_, htU, fun h => hqp ?_⟩
    have h' : t • (q - p) = 0 := by simpa using congrArg (· - p) h
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_left (ne_of_gt ht)))
  /- the link of `p` in `J` against the model -/
  have hJΔ : J.space = Δ := hJ.2
  have hlkJ := faceLink_space_nonempty hJ.1 hpJ (hJΔ ▸ haccΔ)
  have hNJ := isConeNbhd_faceLink hJ.1 hpJ hlkJ
  rw [hJΔ] at hNJ
  obtain ⟨φ₁⟩ := hNJ.nonempty_plEquiv (isConeNbhd_linkModel hpΔ)
  /- transport the star of `p` by `f` -/
  set LJ := (faceLink J {p}).space
  have hLJΔ : LJ ⊆ Δ := hJΔ ▸ SimplicialComplex.space_mono (faceLink_le J _)
  have hconeΔ : coneSet p LJ ⊆ Δ := hNJ.2.2.2.1
  have hkey : ∀ y ∈ LJ, ∀ t ∈ Icc (0 : ℝ) 1, f (t • y + (1 - t) • p) = t • f y + (1 - t) • v := by
    intro y hy t ht
    obtain ⟨ρ, ⟨-, -, hρp⟩, hyρ⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨A, hA⟩ := hJA _ hρp ()
    rw [← hfp]
    exact eq_combo_of_eqOn (convex_convexHull ℝ _) hA
      (convexHull_mono (by simp) hyρ) (subset_convexHull ℝ _ (by simp)) ht
  set L' := f '' LJ
  have hLJpoly : IsCompactPolyhedron LJ := ⟨faceLink J {p}, finite_faces_faceLink hJ.1 _, rfl⟩
  let φ₂ : PLEquiv LJ L' := PLEquiv.ofInjOn' hLJpoly (hf.mono hLJΔ) (hfinj.mono hLJΔ) rfl
  have hcone : coneSet v L' = f '' coneSet p LJ := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
      exact ⟨_, ⟨y, hy, t, ht, rfl⟩, hkey y hy t ht⟩
    · rintro ⟨_, ⟨y, hy, t, ht, rfl⟩, rfl⟩
      exact ⟨f y, ⟨y, hy, rfl⟩, t, ht, hkey y hy t ht⟩
  have hNM : IsConeNbhd M v L' := by
    refine ⟨φ₂.isCompactPolyhedron hLJpoly, ?_, ?_, ?_, ?_⟩
    · rintro ⟨y, hy, hfy⟩
      rw [← hfp] at hfy
      have := hfinj (hLJΔ hy) hpΔ hfy
      exact notMem_space_faceLink (this ▸ hy)
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ t ht t' ht' hEq
      rw [← hkey z hz t ht, ← hkey z' hz' t' ht'] at hEq
      have h := hfinj (hconeΔ ⟨z, hz, t, ht, rfl⟩) (hconeΔ ⟨z', hz', t', ht', rfl⟩) hEq
      rcases isConeInjective_faceLink z hz z' hz' t ht t' ht' h with h0 | ⟨htt, rfl⟩
      · exact .inl h0
      · exact .inr ⟨htt, rfl⟩
    · rw [hcone]
      rintro _ ⟨x, hx, rfl⟩
      exact hBM (hfΔ (hconeΔ hx))
    · rw [hcone]
      have h := e.image_mem_nhdsWithin hfe hconeΔ hpΔ hNJ.2.2.2.2
      rw [hfp] at h
      exact nhdsWithin_le_of_mem hBv h
  /- the link of `v` in `K` -/
  have haccM : ∀ U ∈ 𝓝[K.space] v, ∃ x ∈ U, x ≠ v := by
    intro U hU
    rw [hK.2] at hU
    have hUB : U ∩ B ∈ 𝓝[B] v := inter_mem (nhdsWithin_mono v hBM hU) self_mem_nhdsWithin
    have h := e.symm.image_mem_nhdsWithin hge inter_subset_right hvB hUB
    obtain ⟨_, ⟨u, ⟨huU, huB⟩, rfl⟩, hne⟩ := haccΔ _ h
    exact ⟨u, huU, fun huv => hne (by rw [huv])⟩
  have hNK := isConeNbhd_faceLink hK.1 hv (faceLink_space_nonempty hK.1 hv haccM)
  rw [hK.2] at hNK
  obtain ⟨φ₃⟩ := hNK.nonempty_plEquiv hNM
  let φ := φ₁.trans (φ₂.trans φ₃)
  by_cases hP : suppSet p = Finset.univ
  · exact .inl ((isPLSphere_linkModel hP).of_plEquiv φ)
  · exact .inr ((isPLBall_linkModel hpΔ hP).of_plEquiv φ)

omit [FiniteDimensional ℝ E] in
/-- The link of `insert v τ` is the link of `v` in the link of `τ`. -/
theorem faceLink_faceLink {K : SimplicialComplex ℝ E} {τ : Finset E} {v : E} (hvτ : v ∉ τ) :
    faceLink (faceLink K τ) {v} = faceLink K (insert v τ) := by
  refine SimplicialComplex.ext (Set.ext fun ρ => ?_)
  simp only [mem_faceLink_faces]
  constructor
  · rintro ⟨⟨hρK, hρτ, -⟩, hρv, -, -, hall⟩
    refine ⟨hρK, ?_, ?_⟩
    · rw [Finset.insert_eq, Finset.disjoint_union_right]
      exact ⟨hρv, hρτ⟩
    · rwa [Finset.union_assoc, Finset.singleton_union] at hall
  · rintro ⟨hρK, hdisj, hall⟩
    rw [Finset.insert_eq, Finset.disjoint_union_right] at hdisj
    have hall' : ρ ∪ {v} ∪ τ ∈ K.faces := by rwa [Finset.union_assoc, Finset.singleton_union]
    refine ⟨⟨hρK, hdisj.2, K.down_closed hall' ?_ ?_⟩, hdisj.1,
      K.down_closed hall' Finset.subset_union_left ?_, ?_, hall'⟩
    · exact Finset.union_subset_union Finset.subset_union_left le_rfl
    · exact (K.nonempty_of_mem_faces hρK).mono Finset.subset_union_left
    · exact (K.nonempty_of_mem_faces hρK).mono Finset.subset_union_left
    · rw [Finset.disjoint_union_left]
      exact ⟨hdisj.2, Finset.disjoint_singleton_left.2 hvτ⟩

/-- **Links of faces in PL manifolds** (RS 2.21): in any finite triangulation of a PL
`q`-manifold, the link of a face `σ` with `σ.card + n = q` is a PL `n`-sphere or a PL `n`-ball. -/
theorem IsPLManifold.faceLink {q : ℕ} {M : Set E} (hM : IsPLManifold q M)
    {K : SimplicialComplex ℝ E} (hK : Triangulates K M) {σ : Finset E} (hσ : σ ∈ K.faces)
    {n : ℕ} (hn : σ.card + n = q) :
    IsPLSphere n (TopComb.faceLink K σ).space ∨ IsPLBallE n (TopComb.faceLink K σ).space := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, σ.card = k + 1 :=
    ⟨σ.card - 1, by have := (K.nonempty_of_mem_faces hσ).card_pos; omega⟩
  induction k generalizing σ n with
  | zero =>
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hk
    rw [hk] at hn
    subst hn
    rw [Nat.add_comm] at hM
    exact hM.vertexLink hK hσ
  | succ k ih =>
    -- write `σ = insert v τ`
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hσ
    set τ := σ.erase v
    have hvτ : v ∉ τ := Finset.notMem_erase v σ
    have hστ : insert v τ = σ := Finset.insert_erase hv
    have hτcard : τ.card = k + 1 := by rw [Finset.card_erase_of_mem hv, hk]; rfl
    have hτK : τ ∈ K.faces := K.down_closed hσ (Finset.erase_subset v σ)
      (Finset.card_pos.1 (by omega))
    have hτn : τ.card + (n + 1) = q := by omega
    have hlk := ih hτK hτn hτcard
    have hlkM : IsPLManifold (n + 1) (TopComb.faceLink K τ).space := by
      rcases hlk with h | h
      · exact h.isPLManifold
      · exact h.isPLManifold
    have hvlk : v ∈ (TopComb.faceLink K τ).vertices := by
      rw [SimplicialComplex.mem_vertices]
      refine ⟨K.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v),
        Finset.disjoint_singleton_left.2 hvτ, ?_⟩
      rwa [Finset.singleton_union, hστ]
    have := hlkM.vertexLink ⟨TopComb.finite_faces_faceLink hK.1 τ, rfl⟩ hvlk
    rwa [faceLink_faceLink hvτ, hστ] at this

/-! ### Interior and boundary -/

/-- The **boundary** of a PL `(n+1)`-manifold `M`: the points with a cone neighbourhood in `M`
whose base is a PL `n`-ball. -/
def plManifoldBoundary (n : ℕ) (M : Set E) : Set E :=
  {x ∈ M | ∃ L, IsConeNbhd M x L ∧ IsPLBallE n L}

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- Points of a PL manifold of positive dimension are not isolated. -/
theorem IsPLManifold.exists_ne_of_mem_nhdsWithin {n : ℕ} {M : Set E}
    (hM : IsPLManifold (n + 1) M) {x : E} (hx : x ∈ M) {U : Set E} (hU : U ∈ 𝓝[M] x) :
    ∃ y ∈ U, y ≠ x := by
  obtain ⟨B, hBM, ⟨e⟩, hBx⟩ := hM.2 x hx
  obtain ⟨f, g, -, -, hfe, hge⟩ := e.exists_maps
  have hxB : x ∈ B := mem_of_mem_nhdsWithin hx hBx
  have hUB : U ∩ B ∈ 𝓝[B] x := inter_mem (nhdsWithin_mono x hBM hU) self_mem_nhdsWithin
  have h := e.symm.image_mem_nhdsWithin hge inter_subset_right hxB hUB
  have hgx : g x = (e.toHomeomorph.symm ⟨x, hxB⟩ : Fin (n + 1) → ℝ) := hge ⟨x, hxB⟩
  set c := g x
  have hcI : c ∈ unitCube (n + 1) := by
    rw [hgx]; exact Subtype.coe_prop _
  -- a second point of the cube
  obtain ⟨q, hqI, hqc⟩ : ∃ q ∈ unitCube (n + 1), q ≠ c := by
    by_cases h0 : c = 0
    · exact ⟨1, ⟨fun _ => zero_le_one, fun _ => le_rfl⟩, fun h1 => by
        have := congrFun (h1.trans h0) 0; simp at this⟩
    · exact ⟨0, ⟨fun _ => le_rfl, fun _ => zero_le_one⟩, Ne.symm h0⟩
  have hseg : Tendsto (fun t : ℝ => c + t • (q - c)) (𝓝[>] 0) (𝓝[unitCube (n + 1)] c) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => c + t • (q - c)) (𝓝 0) (𝓝 (c + (0 : ℝ) • (q - c))) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : c + t • (q - c) = t • q + (1 - t) • c := by module
      rw [this]
      exact (convex_Icc (0 : Fin (n + 1) → ℝ) 1) hqI hcI ht.1.le (sub_nonneg.2 ht.2.le)
        (by ring)
  obtain ⟨t, htU, ht⟩ := ((hseg.eventually (eventually_mem_set.2 h)).and
    self_mem_nhdsWithin).exists
  obtain ⟨u, ⟨huU, -⟩, hu⟩ := htU
  refine ⟨u, huU, fun hux => ?_⟩
  rw [hux] at hu
  have h' : t • (q - c) = 0 := by simpa [c] using congrArg (· - c) hu.symm
  exact hqc (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_left (ne_of_gt ht)))

omit [FiniteDimensional ℝ E] in
/-- In a finite triangulation of a PL `(n+1)`-manifold, the link of a vertex is the base of a
cone neighbourhood of the vertex in `M`. -/
theorem IsPLManifold.isConeNbhd_vertexLink {n : ℕ} {M : Set E} (hM : IsPLManifold (n + 1) M)
    {K : SimplicialComplex ℝ E} (hK : Triangulates K M) {v : E} (hv : v ∈ K.vertices) :
    IsConeNbhd M v (TopComb.faceLink K {v}).space := by
  have hvM : v ∈ M := hK.2 ▸ K.vertices_subset_space hv
  have hacc : ∀ U ∈ 𝓝[K.space] v, ∃ x ∈ U, x ≠ v := fun U hU =>
    hM.exists_ne_of_mem_nhdsWithin hvM (hK.2 ▸ hU)
  have h := isConeNbhd_faceLink hK.1 hv (faceLink_space_nonempty hK.1 hv hacc)
  rwa [hK.2] at h

/-- **A vertex lies on the boundary exactly when its link is a PL ball.** -/
theorem IsPLManifold.isPLBall_vertexLink_iff {n : ℕ} {M : Set E} (hM : IsPLManifold (n + 1) M)
    {K : SimplicialComplex ℝ E} (hK : Triangulates K M) {v : E} (hv : v ∈ K.vertices) :
    IsPLBallE n (TopComb.faceLink K {v}).space ↔ v ∈ plManifoldBoundary n M := by
  have hN := hM.isConeNbhd_vertexLink hK hv
  constructor
  · intro h
    exact ⟨hK.2 ▸ K.vertices_subset_space hv, _, hN, h⟩
  · rintro ⟨-, L, hL, hball⟩
    obtain ⟨e⟩ := hN.nonempty_plEquiv hL
    exact hball.of_plEquiv e

/-- **A vertex off the boundary has a PL sphere as its link.** -/
theorem IsPLManifold.isPLSphere_vertexLink_of_notMem {n : ℕ} {M : Set E}
    (hM : IsPLManifold (n + 1) M) {K : SimplicialComplex ℝ E} (hK : Triangulates K M) {v : E}
    (hv : v ∈ K.vertices) (hvb : v ∉ plManifoldBoundary n M) :
    IsPLSphere n (TopComb.faceLink K {v}).space :=
  (hM.vertexLink hK hv).resolve_right fun h => hvb ((hM.isPLBall_vertexLink_iff hK hv).1 h)

end TopComb
