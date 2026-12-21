module

public import TopComb.Unknot.SignedCutLink

@[expose] public section

/-!
# Lemma 1 of the single-ball proof: the star exchange and the statement in all dimensions

* `exists_isPLCone_inter_faceLink`: at a vertex `v ∈ A` of a triangulation in which the embedded
  cone `C` (base `B ⊇ A`) and `A` are full, `C ∩ lk(v)` is an embedded cone whose base contains
  `A ∩ lk(v)`.
* `signedCutExchangeStmt_succ`: the star exchange `SignedCutExchangeStmt (m + 1)` from Lemma 1 for
  `m`-spheres, applied to the link of the zero vertex.
* `signedCutSphereStmt`, `signedCutBallStmt`: **Lemma 1** (signed cut balls) for spheres in all
  dimensions and for balls.
-/

noncomputable section

open Set Geometry Topology

namespace TopComb

variable {s : ℕ} {T : SimplicialComplex ℝ (Fin s → ℝ)} {v : Fin s → ℝ}

/-- **The link of an embedded cone at a base vertex is an embedded cone.** Let `C` be an embedded
cone with base `B`, `A ⊆ B`, with `C` and `A` full in a finite triangulation `T`, and let `v ∈ A`
be a vertex of `T`. Then `C ∩ lk(v, T)` is an embedded cone with a base containing
`A ∩ lk(v, T)`. -/
theorem exists_isPLCone_inter_faceLink {C B A : Set (Fin s → ℝ)} (hTf : T.faces.Finite)
    (hv : v ∈ T.vertices) (hcone : IsPLCone C B) (hAB : A ⊆ B) (hC : IsFullSub C T)
    (hA : IsFullSub A T) (hvA : v ∈ A) :
    ∃ B₁, A ∩ (faceLink T {v}).space ⊆ B₁ ∧ IsPLCone (C ∩ (faceLink T {v}).space) B₁ := by
  classical
  obtain ⟨hBC, s', u, B', hB'p, huB', hiB', e, he⟩ := hcone
  generalize hX'def : insert u (coneSet u B') = X' at e he
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  set Lk := (faceLink T {v}).space with hLkdef
  have hAC : A ⊆ C := hAB.trans hBC
  have hvC : v ∈ C := hAC hvA
  have hgC : ∀ y ∈ C, g y ∈ X' := fun y hy => by rw [hge ⟨y, hy⟩]; exact Subtype.coe_prop _
  have hfg : ∀ y ∈ C, f (g y) = y := fun y hy => by
    rw [hge ⟨y, hy⟩, hfe (e.toHomeomorph.symm ⟨y, hy⟩)]; simp
  have hgf : ∀ x ∈ X', g (f x) = x := fun x hx => by
    rw [hfe ⟨x, hx⟩, hge (e.toHomeomorph ⟨x, hx⟩)]; simp
  have hinjf : InjOn f X' := fun x hx y hy hxy => by rw [← hgf x hx, ← hgf y hy, hxy]
  have hinjg : InjOn g C := fun x hx y hy hxy => by rw [← hfg x hx, ← hfg y hy, hxy]
  have hmapB : ∀ x ∈ X', f x ∈ B ↔ x ∈ B' := fun x hx => by
    rw [hfe ⟨x, hx⟩]; exact he ⟨x, hx⟩
  set b := g v with hbdef
  have hbX : b ∈ X' := hgC v hvC
  have hfb : f b = v := hfg v hvC
  have hbB' : b ∈ B' := (hmapB b hbX).1 (by rw [hfb]; exact hAB hvA)
  set A' := g '' A with hA'def
  have hA'X : A' ⊆ X' := by rintro _ ⟨y, hy, rfl⟩; exact hgC y (hAC hy)
  have hA'B' : A' ⊆ B' := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hmapB _ (hgC y (hAC hy))).1 (by rw [hfg y (hAC hy)]; exact hAB hy)
  have hbA' : b ∈ A' := ⟨v, hvA, rfl⟩
  have hfA' : f '' A' = A := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hfg z (hAC hz)]; exact hz
    · intro hy
      exact ⟨g y, ⟨y, hy, rfl⟩, hfg y (hAC hy)⟩
  have hAp : IsCompactPolyhedron A := by
    obtain ⟨J, hJ, hJT⟩ := hA
    exact ⟨J, hTf.subset fun t ht => hJT.1 ht, hJ.2⟩
  have hA'p : IsCompactPolyhedron A' :=
    (PLEquiv.ofInjOn' hAp (hg.mono hAC) (hinjg.mono hAC) rfl).isCompactPolyhedron hAp
  have hX'eq : X' = coneSet u B' := by
    rw [← hX'def]; exact insert_eq_of_mem ⟨b, hbB', 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hX'p : IsCompactPolyhedron X' := hX'eq ▸ isCompactPolyhedron_coneSet hB'p
  have hub : u ≠ b := fun h => huB' (h ▸ hbB')
  have haccX : ∀ U ∈ 𝓝[X'] b, ∃ z ∈ U, z ≠ b := acc_of_segment hub fun t ht => by
    rw [hX'eq]
    exact ⟨b, hbB', 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by module⟩
  /- The model: the link of `b` in the cone triangulation `u * K`. -/
  obtain ⟨K, J, hK, hJ, hJK, hbK⟩ := exists_triangulation_full hB'p hA'p hA'B' hbA'
  have hseg : ∀ {S : Set (Fin s' → ℝ)}, S ⊆ B' → ∀ x y, x ∈ S → y ∈ S →
      x ∈ segment ℝ u y → x = y := by
    intro S hS x y hx hy hxy
    obtain ⟨a, c, ha, hc, hac, rfl⟩ := hxy
    rcases hiB' _ (hS hx) y (hS hy) 1 ⟨zero_le_one, le_rfl⟩ c ⟨hc, by linarith⟩
      (by rw [show a = 1 - c by linarith]; module) with ⟨h0, -⟩ | ⟨-, h⟩
    · exact absurd h0 one_ne_zero
    · exact h
  have hKB' : K.space ⊆ B' := by rw [hK.2]
  have hapex : K.IsConeApex u :=
    ⟨fun h => huB' (hKB' h), fun x y hx hy hxy => hseg hKB' x y hx hy hxy⟩
  set Lb := (faceLink K {b}).space with hLbdef
  have hLbB' : Lb ⊆ B' := fun y hy => hKB' (SimplicialComplex.space_mono (faceLink_le K _) hy)
  have hapex' : (faceLink K {b}).IsConeApex u :=
    ⟨fun h => huB' (hLbB' h), fun x y hx hy hxy => hseg hLbB' x y hx hy hxy⟩
  have hK₁f : (K.cone u hapex).faces.Finite :=
    (SimplicialComplex.finite_faces_cone_iff hapex).2 hK.1
  have hK₁s : (K.cone u hapex).space = X' := by rw [space_cone_eq, hK.2, hX'def]
  have hbK₁ : b ∈ (K.cone u hapex).vertices := SimplicialComplex.le_cone (h := hapex) hbK
  have hL₁ : (faceLink (K.cone u hapex) {b}).space = insert u (coneSet u Lb) :=
    space_faceLink_cone hapex hapex' hbK
  have hN₁ : IsConeNbhd X' b (insert u (coneSet u Lb)) := by
    have := isConeNbhd_faceLink hK₁f hbK₁ (by rw [hL₁]; exact ⟨u, mem_insert u _⟩)
    rwa [hK₁s, hL₁] at this
  have hJK₁ : IsFullIn J (K.cone u hapex) := hJK.cone hapex
  /- A triangulation of the model on which the identification is affine. -/
  obtain ⟨K₂, J₂, hK₂, hJ₂, hJ₂K₂, hbK₂, haff₂⟩ :=
    exists_triangulation_full_affine hX'p hA'p hA'X hbA' hf
  have hL₂ne : (faceLink K₂ {b}).space.Nonempty :=
    faceLink_space_nonempty hK₂.1 hbK₂ (by rw [hK₂.2]; exact haccX)
  set L₂ := (faceLink K₂ {b}).space with hL₂def
  have hN₂ : IsConeNbhd X' b L₂ := by
    have := isConeNbhd_faceLink hK₂.1 hbK₂ hL₂ne
    rwa [hK₂.2] at this
  have hL₂X : L₂ ⊆ X' := fun y hy => hN₂.2.2.2.1 ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  obtain ⟨hN₂', himg⟩ := isConeNbhd_image_faceLink e hfe hf hK₂ haff₂ hbK₂ hL₂ne
  rw [hfb] at hN₂' himg
  /- The link of `v` in `C`. -/
  obtain ⟨JC, hJC, hJCT⟩ := hC
  have hvJC : v ∈ JC.space := hJC.2 ▸ hvC
  have hJCf : JC.faces.Finite := hTf.subset fun t ht => hJCT.1 ht
  have hvJCv : v ∈ JC.vertices := hJCT.mem_vertices hv hvJC
  have hLC : (faceLink JC {v}).space = Lk ∩ C := by rw [hJCT.space_faceLink hvJC, hJC.2]
  have haccC : ∀ U ∈ 𝓝[C] v, ∃ z ∈ U, z ≠ v := by
    have := e.acc_image hfe hbX haccX
    rwa [hfb] at this
  have hN₀ : IsConeNbhd C v (Lk ∩ C) := by
    have := isConeNbhd_faceLink hJCf hvJCv
      (faceLink_space_nonempty hJCf hvJCv (by rw [hJC.2]; exact haccC))
    rwa [hLC, hJC.2] at this
  /- The comparison of the three links, relative to a subset `YX` of the model. -/
  have core : ∀ YX : Set (Fin s' → ℝ), YX ⊆ X' → IsCompactPolyhedron YX →
      coneSet v (Lk ∩ C) ∩ f '' YX = coneSet v (Lk ∩ C ∩ f '' YX) →
      coneSet b L₂ ∩ YX = coneSet b (L₂ ∩ YX) →
      coneSet b (insert u (coneSet u Lb)) ∩ YX = coneSet b (insert u (coneSet u Lb) ∩ YX) →
      ∃ Φ : PLEquiv (insert u (coneSet u Lb)) (Lk ∩ C),
        ∀ x, (Φ.toHomeomorph x : Fin s → ℝ) ∈ f '' YX ↔ (x : Fin s' → ℝ) ∈ YX := by
    intro YX hYX hYXp h₀ h₂ h₁
    have hL₂p : IsCompactPolyhedron L₂ := hN₂.1
    have h₂' : coneSet v (f '' L₂) ∩ f '' YX = coneSet v (f '' L₂ ∩ f '' YX) := by
      rw [← himg L₂ subset_rfl, ← hinjf.image_inter hN₂.2.2.2.1 hYX, h₂,
        himg _ inter_subset_left, hinjf.image_inter hL₂X hYX]
    have hp : IsCompactPolyhedron (f '' L₂ ∩ f '' YX) := by
      rw [← hinjf.image_inter hL₂X hYX]
      exact (PLEquiv.ofInjOn' (hL₂p.inter hYXp) (hf.mono (inter_subset_left.trans hL₂X))
        (hinjf.mono (inter_subset_left.trans hL₂X)) rfl).isCompactPolyhedron (hL₂p.inter hYXp)
    obtain ⟨φ₁, hφ₁⟩ := hN₀.exists_plEquiv_rel hN₂' h₀ h₂' hp
    obtain ⟨φ₂, hφ₂⟩ := hN₂.exists_plEquiv_rel hN₁ h₂ h₁ (hN₁.1.inter hYXp)
    let ψ : PLEquiv L₂ (f '' L₂) := PLEquiv.ofInjOn' hL₂p (hf.mono hL₂X) (hinjf.mono hL₂X) rfl
    refine ⟨φ₂.trans (ψ.trans φ₁), fun x => ?_⟩
    change (φ₁.toHomeomorph (ψ.toHomeomorph (φ₂.toHomeomorph x)) : Fin s → ℝ) ∈ f '' YX ↔ _
    rw [hφ₁, PLEquiv.ofInjOn'_apply, hinjf.mem_image_iff hYX (hL₂X (φ₂.toHomeomorph x).2),
      hφ₂]
  have hempty : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E) (L : Set E),
      coneSet p L ∩ ∅ = coneSet p (L ∩ ∅) := fun p L => by simp [coneSet]
  obtain ⟨YX, hYXB', hAYX, Φ, hΦ⟩ : ∃ YX : Set (Fin s' → ℝ), YX ⊆ B' ∧ A ∩ Lk ⊆ f '' YX ∧
      ∃ Φ : PLEquiv (insert u (coneSet u Lb)) (Lk ∩ C),
        ∀ x, (Φ.toHomeomorph x : Fin s → ℝ) ∈ f '' YX ↔ (x : Fin s' → ℝ) ∈ YX := by
    by_cases hne : (Lk ∩ A).Nonempty
    · obtain ⟨JA, hJA, hJAT⟩ := hA
      have hvJA : v ∈ JA.space := hJA.2 ▸ hvA
      have hcA : coneSet v Lk ∩ A = coneSet v (Lk ∩ A) := by
        have := hJAT.coneSet_inter hvJA (by rwa [hJA.2])
        rwa [hJA.2] at this
      obtain ⟨z, hzL, hzA⟩ := hne
      have hzv : z ≠ v := fun h => notMem_space_faceLink (h ▸ hzL)
      have haccA : ∀ U ∈ 𝓝[A] v, ∃ w ∈ U, w ≠ v := acc_of_segment hzv fun t ht => by
        have h1 : t • z + (1 - t) • v ∈ coneSet v (Lk ∩ A) :=
          ⟨z, ⟨hzL, hzA⟩, t, ⟨ht.1.le, ht.2⟩, rfl⟩
        rw [← hcA] at h1
        exact h1.2
      let eA : PLEquiv A A' := PLEquiv.ofInjOn' hAp (hg.mono hAC) (hinjg.mono hAC) rfl
      have haccA' : ∀ U ∈ 𝓝[A'] b, ∃ w ∈ U, w ≠ b :=
        eA.acc_image (f := g) (fun x => (PLEquiv.ofInjOn'_apply _ _ _ _ x).symm) hvA haccA
      have hcompat : ∀ {K' J' : SimplicialComplex ℝ (Fin s' → ℝ)}, K'.faces.Finite →
          Triangulates J' A' → IsFullIn J' K' → b ∈ K'.vertices →
          coneSet b (faceLink K' {b}).space ∩ A' = coneSet b ((faceLink K' {b}).space ∩ A') := by
        intro K' J' hK'f hJ' hJ'K' hbK'
        have hbJ' : b ∈ J'.space := hJ'.2 ▸ hbA'
        have hne' := faceLink_space_nonempty hJ'.1 (hJ'K'.mem_vertices hbK' hbJ')
          (by rw [hJ'.2]; exact haccA')
        rw [hJ'K'.space_faceLink hbJ', hJ'.2] at hne'
        have := hJ'K'.coneSet_inter hbJ' (by rwa [hJ'.2])
        rwa [hJ'.2] at this
      refine ⟨A', hA'B', by rw [hfA']; exact inter_subset_left, core A' hA'X hA'p ?_
        (hcompat hK₂.1 hJ₂ hJ₂K₂ hbK₂) ?_⟩
      · rw [hfA']
        ext x
        constructor
        · rintro ⟨hx1, hx2⟩
          have hsub : coneSet v (Lk ∩ C) ⊆ coneSet v Lk :=
            fun _ ⟨y, hy, t, ht, hx⟩ => ⟨y, hy.1, t, ht, hx⟩
          have : x ∈ coneSet v Lk ∩ A := ⟨hsub hx1, hx2⟩
          rw [hcA] at this
          obtain ⟨y, hy, t, ht, rfl⟩ := this
          exact ⟨y, ⟨⟨hy.1, hAC hy.2⟩, hy.2⟩, t, ht, rfl⟩
        · rintro ⟨y, hy, t, ht, rfl⟩
          have h1 : t • y + (1 - t) • v ∈ coneSet v (Lk ∩ A) := ⟨y, ⟨hy.1.1, hy.2⟩, t, ht, rfl⟩
          rw [← hcA] at h1
          exact ⟨⟨y, hy.1, t, ht, rfl⟩, h1.2⟩
      · have := hcompat hK₁f hJ hJK₁ hbK₁
        rwa [hL₁] at this
    · refine ⟨∅, empty_subset _, fun x hx => absurd ⟨x, hx.2, hx.1⟩ hne,
        core ∅ (empty_subset _) isCompactPolyhedron_empty ?_ (hempty _ _) (hempty _ _)⟩
      rw [image_empty]
      exact hempty _ _
  /- The base of the link cone. -/
  set B₁ : Set (Fin s → ℝ) := {y | ∃ x : ↥(insert u (coneSet u Lb) : Set (Fin s' → ℝ)),
    (x : Fin s' → ℝ) ∈ Lb ∧ (Φ.toHomeomorph x : Fin s → ℝ) = y} with hB₁def
  have hLbp : IsCompactPolyhedron Lb := ⟨faceLink K {b}, finite_faces_faceLink hK.1 _, rfl⟩
  refine ⟨B₁, fun y hy => ?_, ⟨?_, s', u, Lb, hLbp, fun h => huB' (hLbB' h),
    fun y hy y' hy' => hiB' y (hLbB' hy) y' (hLbB' hy'),
    Φ.cast rfl (inter_comm _ _), fun x => ?_⟩⟩
  · have hyLC : y ∈ Lk ∩ C := ⟨hy.2, hAC hy.1⟩
    set x := Φ.toHomeomorph.symm ⟨y, hyLC⟩
    have hΦx : (Φ.toHomeomorph x : Fin s → ℝ) = y := by simp [x]
    have hxY : (x : Fin s' → ℝ) ∈ YX := (hΦ x).1 (hΦx ▸ hAYX hy)
    have hxB' := hYXB' hxY
    refine ⟨x, ?_, hΦx⟩
    rcases x.2 with hxu | hxc
    · exact absurd (hxu ▸ hxB') huB'
    · exact hiB'.mem_of_mem_coneSet hLbB' hxB' hxc
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨(Φ.toHomeomorph x).2.2, (Φ.toHomeomorph x).2.1⟩
  · rw [PLEquiv.cast_apply]
    constructor
    · rintro ⟨x', hx', hxx'⟩
      have : x' = x := Φ.toHomeomorph.injective (Subtype.ext hxx')
      rw [← this]
      exact hx'
    · intro hx
      exact ⟨x, hx, rfl⟩

/-- **The star exchange** (`SignedCutExchangeStmt (m + 1)`) from Lemma 1 for `m`-spheres: at a zero
vertex `v`, Lemma 1 on the link sphere gives the ball `{h ≥ 0} ∩ lk(v)`, and the exchange in the
closed star (`isSublevelBall_of_starExchange`) passes from `{h₁ ≥ 0}` to `{h ≥ 0}`. -/
theorem signedCutExchangeStmt_succ (m : ℕ) (hS : SignedCutSphereStmt m) :
    SignedCutExchangeStmt (m + 1) := by
  classical
  intro s M C B A T h h₁ v hM hT hcone hCM hdim hAB hC hA hh hv hvA hh₁ hN₁
  set Lk := (faceLink T {v}).space with hLkdef
  obtain ⟨B₁, hAB₁, hcone₁⟩ := exists_isPLCone_inter_faceLink hT.1 hv hcone hAB hC hA hvA
  have hAC : A ⊆ C := hAB.trans hcone.subset
  have hdim₁ : DimLE (C ∩ Lk) ((m : ℤ) - 1) := by
    have := dimLE_inter_faceLink hC hT.1 (hAC hvA) hdim
    convert this using 1
    push_cast
    ring
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
    Nat.exists_eq_succ_of_ne_zero (pos_of_isPLCone_of_dimLE hcone₁ hdim₁).ne'
  have hLk : IsPLSphere (m' + 1) Lk :=
    hM.isPLManifold.isPLSphere_vertexLink_of_notMem hT hv
      (by rw [hM.plManifoldBoundary_eq_empty]; exact notMem_empty v)
  have hLkT : Triangulates (faceLink T {v}) Lk := ⟨finite_faces_faceLink hT.1 _, rfl⟩
  have hhL : IsSignedFn (faceLink T {v}) (C ∩ Lk) (A ∩ Lk) h := by
    refine ⟨fun t ht => hh.1 t (mem_faceLink_faces.1 ht).1, fun w hw => ?_⟩
    have hwL : w ∈ Lk := (faceLink T {v}).vertices_subset_space hw
    rw [hh.2 w (faceLink_le T _ hw)]
    simp [hwL]
  obtain ⟨hU, -⟩ := hS s Lk (C ∩ Lk) B₁ (A ∩ Lk) (faceLink T {v}) h hLk hLkT hcone₁
    inter_subset_right hdim₁ hAB₁ (hC.restrict (faceLink_le T _) hLkT)
    (hA.restrict (faceLink_le T _) hLkT) hhL
  have hvA₁ : v ∉ (T.restrict (A \ {v})).space := fun h' =>
    (mem_of_mem_restrict_space hv h').2 rfl
  refine isSublevelBall_of_starExchange (m := m') hT hv hLk hh.1 hh₁.1 ?_ ?_ ?_
    (fun x hx => (hh.mem_Icc (hT.2 ▸ hx)).2) hU hN₁
  · rw [hh.2 v hv]; simp [hvA]
  · rw [hh₁.2 v hv]; simp [hvA₁, hAC hvA]
  · intro w hw hwv
    rw [hh₁.2 w hw, hh.2 w hw]
    have hiff : w ∈ (T.restrict (A \ {v})).space ↔ w ∈ A := by
      constructor
      · intro h'
        exact (mem_of_mem_restrict_space hw h').1
      · intro hwA
        refine SimplicialComplex.mem_space_iff.2 ⟨{w},
          SimplicialComplex.mem_restrict_faces.2 ⟨hw, ?_⟩, subset_convexHull ℝ _ (by simp)⟩
        rw [Finset.coe_singleton]
        exact Set.singleton_subset_iff.2 ⟨hwA, hwv⟩
    simp only [hiff]

/-- **Lemma 1 for spheres** (signed cut balls), in all dimensions. -/
theorem signedCutSphereStmt (m : ℕ) : SignedCutSphereStmt m :=
  signedCutSphereStmt_all signedCutExchangeStmt_succ m

/-- **Lemma 1 for balls** (signed cut balls). -/
theorem signedCutBallStmt : SignedCutBallStmt :=
  signedCutBallStmt_of_exchange signedCutExchangeStmt_succ

end TopComb
