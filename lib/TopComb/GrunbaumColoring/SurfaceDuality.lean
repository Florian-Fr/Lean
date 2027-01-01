module

public import TopComb.GrunbaumColoring.DualGraphs

/-!
# Two forms of Grünbaum's conjecture

* `TopComb.GrunbaumColoring.isCubic_dualGraph`,
  `TopComb.GrunbaumColoring.Flag.isPolyhedral_rotationSystem`,
  `TopComb.GrunbaumColoring.Flag.hasGenus_rotationSystem`: **the dual graph of a triangulation of
  the closed orientable surface of genus `g` is a cubic graph with a polyhedral embedding of genus
  `g`.**
* `TopComb.GrunbaumColoring.exists_isGrunbaumColoring_iff_dualGraph`: a triangulated orientable
  surface has a Grünbaum colouring if and only if its dual graph has a Tait colouring.
* `TopComb.GrunbaumColoring.forall_exists_isGrunbaumColoring_iff`: **the two forms of Grünbaum's
  conjecture for the closed orientable surface of genus `g` are equivalent**: all triangulations
  have Grünbaum colourings if and only if all cubic graphs with polyhedral embeddings have Tait
  colourings.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 1.
-/

@[expose] public section

open Equiv.Perm PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace TopComb.GrunbaumColoring

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

section

variable {o : ι → ι → ι → Prop} (h : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o)

include ho in
/-- Each triangle is the triangle of a flag. -/
theorem Flag.exists_tri_eq (σ : {σ : Finset ι // σ ∈ K ∧ σ.card = 3}) :
    ∃ t : Flag K o, t.tri = σ := by
  obtain ⟨e, he, hcard⟩ := Finset.exists_subset_card_eq (s := σ.1) (n := 2) (by rw [σ.2.2]; decide)
  exact (Flag.exists_flag ho he hcard).imp fun _ h1 => h1.1

include h ho in
/-- The dual graph of an oriented triangulated surface is cubic. -/
theorem isCubic_dualGraph : IsCubic (dualGraph K) := by
  intro σ
  obtain ⟨t, rfl⟩ := Flag.exists_tri_eq ho σ
  have h1 : (dualGraph K).neighborSet t.tri = {(Flag.opp h ho t).tri,
      (Flag.opp h ho (Flag.rot ho t)).tri, (Flag.opp h ho (Flag.rot ho (Flag.rot ho t))).tri} := by
    ext τ
    constructor
    · intro hτ
      obtain ⟨s, hs⟩ := (Flag.darts h ho).surjective ⟨(t.tri, τ), hτ⟩
      obtain ⟨h2, rfl⟩ := Prod.mk.inj (congrArg (fun d => d.toProd) hs)
      rcases Flag.eq_of_tri_eq ho h2 with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact Flag.adj_opp h ho t
      · have h2 := Flag.adj_opp h ho (Flag.rot ho t)
        rwa [Flag.tri_rot] at h2
      · have h2 := Flag.adj_opp h ho (Flag.rot ho (Flag.rot ho t))
        rwa [Flag.tri_rot, Flag.tri_rot] at h2
  have key : ∀ s s' : Flag K o, s.tri = s'.tri → s.a ≠ s'.a →
      (Flag.opp h ho s).tri ≠ (Flag.opp h ho s').tri := fun s s' h2 h3 h4 =>
    h3 (congrArg Flag.a ((Flag.darts h ho).injective
      (SimpleGraph.Dart.ext _ _ (Prod.ext h2 h4))))
  rw [h1]
  refine Set.ncard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · exact key _ _ (Flag.tri_rot ho t).symm t.ab
  · exact key _ _ ((Flag.tri_rot ho _).trans (Flag.tri_rot ho t)).symm t.ac
  · exact key _ _ (Flag.tri_rot ho _).symm t.bc

namespace Flag

theorem facesAreCycles_rotationSystem : (rotationSystem h ho).FacesAreCycles := by
  constructor
  · intro d d' h1 h2
    obtain ⟨t, rfl⟩ := (darts h ho).surjective d
    obtain ⟨t', rfl⟩ := (darts h ho).surjective d'
    rw [sameFace_iff] at h1
    rcases eq_of_tri_eq ho h2 with h3 | h3 | h3
    · rw [h3]
    · rw [h3] at h1
      exact absurd h1.symm t'.ab
    · rw [h3] at h1
      exact absurd h1.symm t'.ac
  · intro d h1
    obtain ⟨t, rfl⟩ := (darts h ho).surjective d
    rw [darts_symm, sameFace_iff] at h1
    exact t.ab h1

/-- The rotation system of the dual graph is a polyhedral embedding. -/
theorem isPolyhedral_rotationSystem : (rotationSystem h ho).IsPolyhedral := by
  have := finite_triangles h
  have h1 := facesAreCycles_rotationSystem h ho
  refine RotationSystem.isPolyhedral_of_isCubic (isCubic_dualGraph h ho) h1
    (h1.shareAtMostOneEdge_iff.2 fun d d' h2 h3 => ?_)
  obtain ⟨t, rfl⟩ := (darts h ho).surjective d
  obtain ⟨t', rfl⟩ := (darts h ho).surjective d'
  rw [sameFace_iff] at h2
  rw [darts_symm, darts_symm, sameFace_iff] at h3
  rw [ext_ab ho h2 h3]

include h ho in
/-- Each edge of the surface belongs to a flag. -/
theorem exists_flag_of_mem {x y : ι} (hK : ({x, y} : Finset ι) ∈ K) :
    ∃ t : Flag K o, x ∈ t.tri.1 ∧ y ∈ t.tri.1 := by
  obtain ⟨τ, h1, h2, h3⟩ := h.isPure.exists_coface hK
  obtain ⟨t, ht⟩ := exists_tri_eq ho ⟨τ, h1, h3⟩
  refine ⟨t, ?_, ?_⟩ <;> rw [ht] <;> exact h2 (by simp)

include h ho in
/-- The dual graph of a connected oriented triangulated surface is connected. -/
theorem connected_dualGraph (hc : IsConnectedComplex K) : (dualGraph K).Connected := by
  have := finite_triangles h
  -- triangles with a common vertex are in the same component
  have h1 : ∀ t t' : Flag K o, t.a = t'.a → (dualGraph K).Reachable t.tri t'.tri := by
    intro t t' ha
    refine sameCycle_induction (P := fun d => (dualGraph K).Reachable t.tri d.fst) (fun d hd => ?_)
      ((sameFace_iff h ho t t').2 ha) (SimpleGraph.Reachable.refl _)
    rw [RotationSystem.fst_facePerm]
    exact hd.trans d.adj.reachable
  have h2 : ∀ (σ τ : {σ : Finset ι // σ ∈ K ∧ σ.card = 3}) (x : ι), x ∈ σ.1 → x ∈ τ.1 →
      (dualGraph K).Reachable σ τ := by
    have h3 : ∀ (σ : {σ : Finset ι // σ ∈ K ∧ σ.card = 3}) (x : ι), x ∈ σ.1 →
        ∃ t : Flag K o, t.tri = σ ∧ t.a = x := by
      intro σ x hx
      obtain ⟨t, rfl⟩ := exists_tri_eq ho σ
      rcases mem_tri.1 hx with rfl | rfl | rfl
      · exact ⟨t, rfl, rfl⟩
      · exact ⟨rot ho t, tri_rot ho t, rfl⟩
      · exact ⟨rot ho (rot ho t), (tri_rot ho _).trans (tri_rot ho t), rfl⟩
    intro σ τ x hx hx'
    obtain ⟨t, rfl, ht⟩ := h3 σ x hx
    obtain ⟨t', rfl, ht'⟩ := h3 τ x hx'
    exact h1 t t' (ht.trans ht'.symm)
  have h4 : ∀ x y, Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) x y →
      ∀ σ τ : {σ : Finset ι // σ ∈ K ∧ σ.card = 3}, x ∈ σ.1 → y ∈ τ.1 →
        (dualGraph K).Reachable σ τ := by
    intro x y hxy
    induction hxy with
    | refl => exact fun σ τ => h2 σ τ x
    | @tail y z _ hyz ih =>
      intro σ τ hx hz
      obtain ⟨t, hy', hz'⟩ := exists_flag_of_mem h ho hyz
      exact (ih σ t.tri hx hy').trans (h2 t.tri τ z hz' hz)
  have hsing : ∀ {σ : Finset ι} {x : ι}, σ ∈ K → x ∈ σ → ({x} : Finset ι) ∈ K := fun hσ hx =>
    K.isRelLowerSet_faces hσ |>.2 (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty _)
  have hne : Nonempty {σ : Finset ι // σ ∈ K ∧ σ.card = 3} := by
    obtain ⟨x, hx⟩ := hc.1
    obtain ⟨τ, h5, -, h6⟩ := h.isPure.exists_coface hx
    exact ⟨⟨τ, h5, h6⟩⟩
  refine ⟨fun σ τ => ?_⟩
  obtain ⟨s, rfl⟩ := exists_tri_eq ho σ
  obtain ⟨t, rfl⟩ := exists_tri_eq ho τ
  have hs : s.a ∈ s.tri.1 := mem_tri.2 (.inl rfl)
  have ht : t.a ∈ t.tri.1 := mem_tri.2 (.inl rfl)
  exact h4 s.a t.a (hc.2 _ _ (hsing s.mem hs) (hsing t.mem ht)) _ _ hs ht

/-- The embedding has one face for each vertex of the surface. -/
theorem card_face_rotationSystem :
    Nat.card (rotationSystem h ho).Face = K.faceCount 0 := by
  -- the first vertex of the flags of a face
  let f : (rotationSystem h ho).Face → Finset ι := fun F =>
    Quotient.liftOn F (fun d => {((darts h ho).symm d).a}) fun d d' hd => by
      obtain ⟨t, rfl⟩ := (darts h ho).surjective d
      obtain ⟨t', rfl⟩ := (darts h ho).surjective d'
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, (sameFace_iff h ho t t').1 hd]
  have hf : ∀ t, f ((rotationSystem h ho).face (darts h ho t)) = {t.a} := fun t => by
    change ({((darts h ho).symm (darts h ho t)).a} : Finset ι) = {t.a}
    rw [Equiv.symm_apply_apply]
  have hinj : Function.Injective f := by
    intro F F' hF
    obtain ⟨d, rfl⟩ := RotationSystem.exists_face_eq F
    obtain ⟨d', rfl⟩ := RotationSystem.exists_face_eq F'
    obtain ⟨t, rfl⟩ := (darts h ho).surjective d
    obtain ⟨t', rfl⟩ := (darts h ho).surjective d'
    rw [hf, hf] at hF
    exact RotationSystem.face_eq_iff.2 ((sameFace_iff h ho t t').2 (Finset.singleton_injective hF))
  rw [faceCount_def, Nat.card_congr (Equiv.ofInjective f hinj), Nat.card_coe_set_eq]
  congr 1
  ext σ
  rw [Set.mem_range, Set.mem_ofPred_eq, zero_add]
  constructor
  · rintro ⟨F, rfl⟩
    obtain ⟨d, rfl⟩ := RotationSystem.exists_face_eq F
    obtain ⟨t, rfl⟩ := (darts h ho).surjective d
    rw [hf]
    exact ⟨K.isRelLowerSet_faces t.mem |>.2 (Finset.singleton_subset_iff.2 (by simp))
      (Finset.singleton_nonempty _), Finset.card_singleton _⟩
  · rintro ⟨hσ, h1⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    obtain ⟨τ, h2, h3, h4⟩ := h.isPure.exists_coface hσ
    obtain ⟨t, ht⟩ := exists_tri_eq ho ⟨τ, h2, h4⟩
    have hx : x ∈ t.tri.1 := by rw [ht]; exact h3 (Finset.mem_singleton_self x)
    rcases mem_tri.1 hx with rfl | rfl | rfl
    · exact ⟨_, hf t⟩
    · exact ⟨_, hf (rot ho t)⟩
    · exact ⟨_, hf (rot ho (rot ho t))⟩

/-- The Euler characteristic of the embedding is that of the surface. -/
theorem eulerChar_rotationSystem : (rotationSystem h ho).eulerChar = K.eulerChar := by
  have := finite_triangles h
  have h1 := h.two_mul_faceCount_one
  have h2 := h.eulerChar_eq
  have h3 := two_mul_card_edgeSet (dualGraph K)
  rw [(isCubic_dualGraph h ho).card_dart] at h3
  have h4 : Nat.card {σ : Finset ι // σ ∈ K ∧ σ.card = 3} = K.faceCount 2 := by
    rw [faceCount_def]
    exact Nat.card_coe_set_eq {σ : Finset ι | σ ∈ K ∧ σ.card = 3}
  rw [h4] at h3
  rw [RotationSystem.eulerChar, h4, card_face_rotationSystem]
  omega

/-- The embedding of the dual graph has genus `g` if the surface is homeomorphic to the closed
orientable surface of genus `g`. -/
theorem hasGenus_rotationSystem {ι : Type} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {o : ι → ι → ι → Prop} (h : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o)
    (hc : IsConnectedComplex K) {g : ℕ}
    (e : Nerve.Poly K ≃ₜ WordSpace (SurfaceType.orientable g).word) :
    (rotationSystem h ho).HasGenus g :=
  ⟨connected_dualGraph h ho hc, by
    rw [eulerChar_rotationSystem, ← h.eulerChar_surfaceType e]
    rfl⟩

end Flag

/-! ### Colourings -/

include h ho in
/-- **Grünbaum colourings and Tait colourings.** A triangulated orientable surface has a Grünbaum
colouring if and only if its dual graph has a Tait colouring (Section 1 of arXiv:2612.12823). -/
theorem exists_isGrunbaumColoring_iff_dualGraph :
    (∃ c, IsGrunbaumColoring K c) ↔ (dualGraph K).EdgeColorable 3 := by
  classical
  rw [edgeColorable_three_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun σ τ => c (σ.1 ∩ τ.1), fun σ τ => congrArg c (Finset.inter_comm _ _),
      fun σ τ τ' hτ hτ' he => ?_⟩
    have h1 := hc σ.1 σ.2.1 σ.2.2 _ Finset.inter_subset_left _ Finset.inter_subset_left hτ.2 hτ'.2
      he
    -- both darts come from flags of the same triangle with the same edge
    obtain ⟨t, ht⟩ := (Flag.darts h ho).surjective ⟨(σ, τ), hτ⟩
    obtain ⟨t', ht'⟩ := (Flag.darts h ho).surjective ⟨(σ, τ'), hτ'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg (fun d => d.toProd) ht)
    obtain ⟨h2, rfl⟩ := Prod.mk.inj (congrArg (fun d => d.toProd) ht')
    rw [Flag.tri_inter_tri_opp, ← h2, Flag.tri_inter_tri_opp] at h1
    have h3 : t = t' := by
      rcases Flag.eq_of_tri_eq ho h2 with h3 | h3 | h3
      · exact h3.symm
      · have h4 : t'.b ∈ ({t.a, t.b} : Finset ι) := h1 ▸ by simp
        rw [h3, Finset.mem_insert, Finset.mem_singleton] at h4
        exact (h4.elim t.ac.symm t.bc.symm).elim
      · have h4 : t'.a ∈ ({t.a, t.b} : Finset ι) := h1 ▸ by simp
        rw [h3, Finset.mem_insert, Finset.mem_singleton] at h4
        exact (h4.elim t.ac.symm t.bc.symm).elim
    rw [h3]
  · rintro ⟨u, hu, hu'⟩
    let c : Finset ι → Fin 3 := fun e =>
      if h1 : ∃ t : Flag K o, {t.a, t.b} = e then
        u h1.choose.tri (Flag.opp h ho h1.choose).tri else 0
    have hc : ∀ t : Flag K o, c {t.a, t.b} = u t.tri (Flag.opp h ho t).tri := fun t => by
      have h1 : ∃ t' : Flag K o, ({t'.a, t'.b} : Finset ι) = {t.a, t.b} := ⟨t, rfl⟩
      change dite _ _ _ = _
      rw [dite_eq_left h1]
      have h2 := h1.choose_spec
      generalize h1.choose = t' at h2
      have ha : t'.a ∈ ({t.a, t.b} : Finset ι) := h2 ▸ by simp
      have hb : t'.b ∈ ({t.a, t.b} : Finset ι) := h2 ▸ by simp
      rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) t'.ab
      · rw [Flag.ext_ab ho ha hb]
      · rw [show t' = Flag.opp h ho t from Flag.ext_ab ho ha hb, Flag.opp_opp]
        exact hu _ _
      · exact absurd (ha.trans hb.symm) t'.ab
    refine ⟨c, fun σ hσ hσ' e he e' he' hcard hcard' h3 => ?_⟩
    obtain ⟨t, ht, rfl⟩ := Flag.exists_flag ho (σ := ⟨σ, hσ, hσ'⟩) he hcard
    obtain ⟨t', ht', rfl⟩ := Flag.exists_flag ho (σ := ⟨σ, hσ, hσ'⟩) he' hcard'
    have h4 : t'.tri = t.tri := ht'.trans ht.symm
    have h5 := Flag.adj_opp h ho t'
    rw [hc, hc, h4] at h3
    rw [h4] at h5
    have h6 := hu' _ _ _ (Flag.adj_opp h ho t) h5 h3
    rw [← Flag.tri_inter_tri_opp h ho t, ← Flag.tri_inter_tri_opp h ho t', h4, h6]

end

/-- **The two forms of Grünbaum's conjecture.** For the closed orientable surface of genus `g` the
following are equivalent (Section 1 of arXiv:2612.12823): every triangulation of the surface has a
Grünbaum colouring; every finite cubic graph with a polyhedral embedding in the surface has a Tait
colouring. -/
theorem forall_exists_isGrunbaumColoring_iff (g : ℕ) :
    (∀ (ι : Type) [DecidableEq ι] (K : PreAbstractSimplicialComplex ι), IsTriangulatedSurface K →
      IsConnectedComplex K → Nonempty (Nerve.Poly K ≃ₜ WordSpace (SurfaceType.orientable g).word) →
        ∃ c, IsGrunbaumColoring K c) ↔
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsCubic G → HasPolyhedralEmbedding G g →
      G.EdgeColorable 3 := by
  constructor
  · rintro h V _ G hG ⟨R, hR, hR'⟩
    exact (RotationSystem.exists_isGrunbaumColoring_dualComplex_iff hG hR').1 (h _ R.dualComplex
      (RotationSystem.isTriangulatedSurface_dualComplex hG hR'.1 hR'.shareAtMostOneEdge)
      (RotationSystem.isConnectedComplex_dualComplex hG hR.1)
      (RotationSystem.nonempty_dualComplex_homeomorph hG hR' hR))
  · rintro h ι _ K hK hc ⟨e⟩
    obtain ⟨o, ho⟩ := (hK.isOrientable_iff_surfaceType hc e).2 trivial
    have := finite_triangles hK
    exact (exists_isGrunbaumColoring_iff_dualGraph hK ho).2 (h _ _ (isCubic_dualGraph hK ho)
      ⟨_, Flag.hasGenus_rotationSystem hK ho hc e, Flag.isPolyhedral_rotationSystem hK ho⟩)

end TopComb.GrunbaumColoring
