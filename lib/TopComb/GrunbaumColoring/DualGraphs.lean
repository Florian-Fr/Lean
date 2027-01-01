module

public import TopComb.GrunbaumColoring.GrunbaumColorings

/-!
# The dual graph of an oriented triangulated surface

The dual graph of a triangulated surface has the triangles as vertices, and two triangles are
adjacent if they have a common edge. A coherent orientation of the triangles gives a rotation system
of this graph.

* `TopComb.GrunbaumColoring.dualGraph`: the dual graph.
* `TopComb.GrunbaumColoring.Flag`: the oriented triangles with a first vertex; they correspond to
  the darts of the dual graph (`TopComb.GrunbaumColoring.Flag.darts`).
* `TopComb.GrunbaumColoring.Flag.rotationSystem`: the rotation system of the dual graph.
* `TopComb.GrunbaumColoring.Flag.sameFace_iff`: the faces of this rotation system correspond to the
  vertices of the surface.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 1.
-/

@[expose] public section

open Equiv.Perm PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace TopComb.GrunbaumColoring

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- The **dual graph** of a complex: the vertices are the triangles, and two triangles are adjacent
if they have a common edge. -/
def dualGraph (K : PreAbstractSimplicialComplex ι) :
    SimpleGraph {σ : Finset ι // σ ∈ K ∧ σ.card = 3} where
  Adj σ τ := σ ≠ τ ∧ (σ.1 ∩ τ.1).card = 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem finite_triangles (h : IsTriangulatedSurface K) :
    Finite {σ : Finset ι // σ ∈ K ∧ σ.card = 3} :=
  (h.finite.subset fun _ hσ => hσ.1 : {σ : Finset ι | σ ∈ K ∧ σ.card = 3}.Finite)

/-- A triangle is determined by an edge and its third vertex. -/
theorem third_eq {a b c d : ι} (hc : c ≠ a) (hc' : c ≠ b)
    (h : ({a, b, c} : Finset ι) = {a, b, d}) : c = d := by
  have h1 : c ∈ ({a, b, d} : Finset ι) := h ▸ by simp
  simpa [hc, hc'] using h1

/-- The second triangle at an edge of a triangle. -/
theorem exists_opposite (h : IsTriangulatedSurface K) {a b c : ι} (hK : ({a, b, c} : Finset ι) ∈ K)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : ∃ d, ({a, b, d} : Finset ι) ∈ K ∧ d ≠ a ∧ d ≠ b ∧
      d ≠ c ∧ ∀ e, ({a, b, e} : Finset ι) ∈ K → e ≠ a → e ≠ b → e ≠ c → e = d := by
  have hsub : ({a, b} : Finset ι) ⊆ {a, b, c} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have h1 := h.ncard_incidentFacets (K.isRelLowerSet_faces hK |>.2 hsub (by simp))
    (Finset.card_pair hab)
  have hmem : ∀ e, ({a, b, e} : Finset ι) ∈ K → e ≠ a → e ≠ b →
      ({a, b, e} : Finset ι) ∈ K.incidentFacets 2 {a, b} := fun e he hea heb =>
    mem_incidentFacets_iff.2 ⟨he, by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto, Finset.card_eq_three.2 ⟨a, b, e, hab, hea.symm, heb.symm, rfl⟩⟩
  obtain ⟨σ, hσ, hne⟩ := Set.exists_ne_of_one_lt_ncard (by rw [h1]; decide)
    ({a, b, c} : Finset ι)
  obtain ⟨hσK, hσs, hσc⟩ := mem_incidentFacets_iff.1 hσ
  obtain ⟨d, hd, hds⟩ : ∃ d ∈ σ, d ∉ ({a, b} : Finset ι) :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_pair hab, hσc]; decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hds
  obtain rfl : ({a, b, d} : Finset ι) = σ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hσs (by simp)
      · exact hσs (by simp)
      · exact hd
    · rw [hσc, Finset.card_eq_three.2 ⟨a, b, d, hab, Ne.symm hds.1, Ne.symm hds.2, rfl⟩]
  refine ⟨d, hσK, hds.1, hds.2, fun h2 => hne (by rw [h2]), fun e he hea heb hec => ?_⟩
  by_contra hed
  -- otherwise there are three triangles at the edge
  have h2 : ({{a, b, c}, {a, b, d}, {a, b, e}} : Set (Finset ι)) ⊆ K.incidentFacets 2 {a, b} := by
    rintro _ (rfl | rfl | rfl)
    · exact hmem c hK hac.symm hbc.symm
    · exact hσ
    · exact hmem e he hea heb
  have h3 := Set.ncard_le_ncard h2 (Set.finite_of_ncard_ne_zero (by rw [h1]; decide))
  rw [h1, Set.ncard_eq_three.2 ⟨_, _, _, hne.symm,
    fun h4 => hec (third_eq hea heb h4.symm), fun h4 => hed (third_eq hea heb h4.symm), rfl⟩] at h3
  omega

/-- A **flag** is a triangle with the vertices `a, b, c` in the cyclic order that is given by the
orientation `o`. It stands for the passage across the edge `{a, b}`. -/
@[ext]
structure Flag (K : PreAbstractSimplicialComplex ι) (o : ι → ι → ι → Prop) where
  /-- The first vertex. -/
  a : ι
  /-- The second vertex. -/
  b : ι
  /-- The third vertex. -/
  c : ι
  /-- The three vertices form a triangle. -/
  mem : ({a, b, c} : Finset ι) ∈ K
  /-- The vertices are different. -/
  ab : a ≠ b
  /-- The vertices are different. -/
  bc : b ≠ c
  /-- The vertices are different. -/
  ac : a ≠ c
  /-- The vertices are in the cyclic order of the orientation. -/
  ori : o a b c

namespace Flag

variable {o : ι → ι → ι → Prop}

/-- The triangle of a flag. -/
def tri (t : Flag K o) : {σ : Finset ι // σ ∈ K ∧ σ.card = 3} :=
  ⟨{t.a, t.b, t.c}, t.mem, Finset.card_eq_three.2 ⟨_, _, _, t.ab, t.ac, t.bc, rfl⟩⟩

theorem mem_tri {t : Flag K o} {x : ι} : x ∈ t.tri.1 ↔ x = t.a ∨ x = t.b ∨ x = t.c := by
  simp [tri]

variable (h : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o)

/-- The flag `b, c, a`. -/
def rot (ho : IsCoherentOrientation K o) (t : Flag K o) : Flag K o where
  a := t.b
  b := t.c
  c := t.a
  mem := by
    have h1 : ({t.b, t.c, t.a} : Finset ι) = {t.a, t.b, t.c} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact h1 ▸ t.mem
  ab := t.bc
  bc := t.ac.symm
  ac := t.ab.symm
  ori := (ho _ _ _ t.mem t.ab t.bc t.ac).1.1 t.ori

theorem rot_rot_rot (t : Flag K o) : rot ho (rot ho (rot ho t)) = t := rfl

theorem tri_rot (t : Flag K o) : (rot ho t).tri = t.tri := by
  refine Subtype.ext (Finset.ext fun x => ?_)
  rw [mem_tri, mem_tri]
  change x = t.b ∨ x = t.c ∨ x = t.a ↔ _
  tauto

include ho in
/-- The third vertex is determined by the first two. -/
theorem ext_ab {t t' : Flag K o} (h1 : t.a = t'.a) (h2 : t.b = t'.b) : t = t' := by
  refine Flag.ext h1 h2 (by_contra fun h3 => ?_)
  have h4 := (ho _ _ _ t.mem t.ab t.bc t.ac).2.2 t'.c (by rw [h1, h2]; exact t'.mem)
    (by rw [h1]; exact t'.ac.symm) (by rw [h2]; exact t'.bc.symm) (Ne.symm h3)
  exact h4.1 t.ori (by rw [h1, h2]; exact t'.ori)

include ho in
/-- The flags of a triangle are the rotations of one flag. -/
theorem eq_of_tri_eq {t t' : Flag K o} (h1 : t'.tri = t.tri) :
    t' = t ∨ t' = rot ho t ∨ t' = rot ho (rot ho t) := by
  -- two flags of the same triangle with the same first vertex agree
  have key : ∀ {s s' : Flag K o}, s'.tri = s.tri → s'.a = s.a → s' = s := by
    intro s s' h2 h3
    have hb : s'.b ∈ s.tri.1 := by rw [← h2, mem_tri]; exact .inr (.inl rfl)
    have hc : s'.c ∈ s.tri.1 := by rw [← h2, mem_tri]; exact .inr (.inr rfl)
    rw [mem_tri] at hb hc
    rcases hb.resolve_left fun h4 => s'.ab (h3.trans h4.symm) with h4 | h4
    · exact ext_ab ho h3 h4
    · have h5 := (hc.resolve_left fun h5 => s'.ac (h3.trans h5.symm)).resolve_right
        fun h5 => s'.bc (h4.trans h5.symm)
      -- the opposite cyclic order
      have h6 := (ho _ _ _ s.mem s.ab s.bc s.ac).2.1.1 s.ori
      have h7 := (ho _ _ _ s'.mem s'.ab s'.bc s'.ac).1.1 s'.ori
      have h8 := (ho _ _ _ (rot ho s').mem (rot ho s').ab (rot ho s').bc (rot ho s').ac).1.1 h7
      change o s'.c s'.a s'.b at h8
      rw [h3, h4, h5] at h8
      exact absurd h8 h6
  have ha : t'.a ∈ t.tri.1 := by rw [← h1, mem_tri]; exact .inl rfl
  rcases mem_tri.1 ha with h2 | h2 | h2
  · exact .inl (key h1 h2)
  · exact .inr (.inl (key (h1.trans (tri_rot ho t).symm) h2))
  · exact .inr (.inr (key (h1.trans ((tri_rot ho t).symm.trans (tri_rot ho _).symm)) h2))

/-- The flag on the other side of the edge `{a, b}`. -/
noncomputable def opp (t : Flag K o) : Flag K o where
  a := t.b
  b := t.a
  c := (exists_opposite h t.mem t.ab t.bc t.ac).choose
  mem := by
    have h1 := (exists_opposite h t.mem t.ab t.bc t.ac).choose_spec.1
    rwa [Finset.insert_comm] at h1
  ab := t.ab.symm
  bc := (exists_opposite h t.mem t.ab t.bc t.ac).choose_spec.2.1.symm
  ac := (exists_opposite h t.mem t.ab t.bc t.ac).choose_spec.2.2.1.symm
  ori := by
    obtain ⟨h1, h2, h3, h4, -⟩ := (exists_opposite h t.mem t.ab t.bc t.ac).choose_spec
    exact by_contra fun h5 => ((ho _ _ _ t.mem t.ab t.bc t.ac).2.2 _ h1 h2 h3 h4).1 t.ori
      ((ho _ _ _ h1 t.ab h3.symm h2.symm).2.1.2 h5)

theorem opp_a (t : Flag K o) : (opp h ho t).a = t.b := rfl

theorem opp_b (t : Flag K o) : (opp h ho t).b = t.a := rfl

theorem opp_c_ne (t : Flag K o) : (opp h ho t).c ≠ t.c :=
  (exists_opposite h t.mem t.ab t.bc t.ac).choose_spec.2.2.2.1

theorem opp_opp (t : Flag K o) : opp h ho (opp h ho t) = t := ext_ab ho rfl rfl

/-- The common edge of the triangles of a flag and the opposite flag. -/
theorem tri_inter_tri_opp (t : Flag K o) : t.tri.1 ∩ (opp h ho t).tri.1 = {t.a, t.b} := by
  ext x
  rw [Finset.mem_inter, mem_tri, mem_tri, opp_a, opp_b, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, h2⟩
    · exact .inl rfl
    · exact .inr rfl
    · rcases h2 with h2 | h2 | h2
      · exact .inr h2
      · exact .inl h2
      · exact absurd h2.symm (opp_c_ne h ho t)
  · tauto

theorem adj_opp (t : Flag K o) : (dualGraph K).Adj t.tri (opp h ho t).tri := by
  refine ⟨fun h1 => ?_, ?_⟩
  · have h2 : t.c ∈ t.tri.1 ∩ (opp h ho t).tri.1 := by
      rw [← h1, Finset.inter_self, mem_tri]
      exact .inr (.inr rfl)
    rw [tri_inter_tri_opp, Finset.mem_insert, Finset.mem_singleton] at h2
    exact h2.elim t.ac.symm t.bc.symm
  · rw [tri_inter_tri_opp, Finset.card_pair t.ab]

/-- Each edge of a triangle belongs to a flag of this triangle. -/
theorem exists_flag (ho : IsCoherentOrientation K o) {σ : {σ : Finset ι // σ ∈ K ∧ σ.card = 3}}
    {e : Finset ι} (he : e ⊆ σ.1) (hcard : e.card = 2) :
    ∃ t : Flag K o, t.tri = σ ∧ {t.a, t.b} = e := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨c, hc, hcs⟩ : ∃ c ∈ σ.1, c ∉ ({a, b} : Finset ι) :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [hcard, σ.2.2]; decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcs
  have hσ : ({a, b, c} : Finset ι) = σ.1 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact he (by simp)
      · exact he (by simp)
      · exact hc
    · rw [σ.2.2, Finset.card_eq_three.2 ⟨a, b, c, hab, Ne.symm hcs.1, Ne.symm hcs.2, rfl⟩]
  have hK : ({a, b, c} : Finset ι) ∈ K := hσ ▸ σ.2.1
  by_cases h1 : o a b c
  · exact ⟨⟨a, b, c, hK, hab, Ne.symm hcs.2, Ne.symm hcs.1, h1⟩, Subtype.ext hσ, rfl⟩
  · refine ⟨⟨b, a, c, by rwa [Finset.insert_comm], hab.symm, Ne.symm hcs.1, Ne.symm hcs.2, ?_⟩,
      Subtype.ext ?_, Finset.pair_comm _ _⟩
    · exact by_contra fun h2 => h1
        ((ho a b c hK hab (Ne.symm hcs.2) (Ne.symm hcs.1)).2.1.2 h2)
    · rw [← hσ]
      exact Finset.insert_comm _ _ _

/-- The flags of an oriented triangulated surface are the darts of the dual graph. -/
noncomputable def darts : Flag K o ≃ (dualGraph K).Dart :=
  Equiv.ofBijective (fun t => ⟨(t.tri, (opp h ho t).tri), adj_opp h ho t⟩) (by
    constructor
    · intro t t' he
      have h1 := congrArg (fun d => d.toProd) he
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      have h4 : ({t.a, t.b} : Finset ι) = {t'.a, t'.b} := by
        rw [← tri_inter_tri_opp h ho t, ← tri_inter_tri_opp h ho t', h2, h3]
      rcases eq_of_tri_eq ho h2 with h5 | h5 | h5
      · exact h5
      · have h6 : t'.a ∈ ({t.a, t.b} : Finset ι) := h4 ▸ by simp
        rw [h5, Finset.mem_insert, Finset.mem_singleton] at h6
        exact (h6.elim t'.ab t'.ac).elim
      · have h6 : t'.b ∈ ({t.a, t.b} : Finset ι) := h4 ▸ by simp
        rw [h5, Finset.mem_insert, Finset.mem_singleton] at h6
        exact (h6.elim t'.bc t'.ab.symm).elim
    · rintro ⟨⟨σ, τ⟩, hne, hcard⟩
      obtain ⟨t, rfl, he⟩ := exists_flag ho (σ := σ) Finset.inter_subset_left hcard
      obtain ⟨t', rfl, he'⟩ := exists_flag ho (σ := τ) Finset.inter_subset_right hcard
      refine ⟨t, SimpleGraph.Dart.ext _ _ (Prod.ext rfl ?_)⟩
      -- the flag of the second triangle is the opposite flag
      have ha : t'.a ∈ ({t.a, t.b} : Finset ι) := by rw [he, ← he']; simp
      have hb : t'.b ∈ ({t.a, t.b} : Finset ι) := by rw [he, ← he']; simp
      rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) t'.ab
      · exact absurd (congrArg tri (ext_ab ho ha hb)).symm hne
      · exact congrArg tri (ext_ab ho (t := opp h ho t) (t' := t') ha.symm hb.symm)
      · exact absurd (ha.trans hb.symm) t'.ab)

theorem fst_darts (t : Flag K o) : (darts h ho t).fst = t.tri := rfl

theorem darts_symm (t : Flag K o) : (darts h ho t).symm = darts h ho (opp h ho t) :=
  SimpleGraph.Dart.ext _ _ (Prod.ext rfl (congrArg tri (opp_opp h ho t)).symm)

/-- The permutation of the flags of each triangle. -/
def rotEquiv : Equiv.Perm (Flag K o) where
  toFun := rot ho
  invFun t := rot ho (rot ho t)
  left_inv := rot_rot_rot ho
  right_inv := rot_rot_rot ho

/-- The **rotation system of the dual graph** of an oriented triangulated surface: the edges of each
triangle in the cyclic order that is given by the orientation. -/
noncomputable def rotationSystem : RotationSystem (dualGraph K) where
  next := (darts h ho).permCongr (rotEquiv ho)
  fst_next d := by
    obtain ⟨t, rfl⟩ := (darts h ho).surjective d
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact tri_rot ho t
  sameCycle d d' hd := by
    obtain ⟨t, rfl⟩ := (darts h ho).surjective d
    obtain ⟨t', rfl⟩ := (darts h ho).surjective d'
    refine (sameCycle_congr (darts h ho) (f := rotEquiv ho) fun d => ?_).2 ?_
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    · rcases eq_of_tri_eq ho hd.symm with rfl | rfl | rfl
      · exact SameCycle.refl _ _
      · exact (SameCycle.refl (rotEquiv ho) t).apply_right
      · exact (SameCycle.refl (rotEquiv ho) t).apply_right.apply_right

theorem next_darts (t : Flag K o) :
    (rotationSystem h ho).next (darts h ho t) = darts h ho (rot ho t) := by
  change (darts h ho).permCongr _ _ = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem facePerm_darts (t : Flag K o) :
    (rotationSystem h ho).facePerm (darts h ho t) = darts h ho (rot ho (opp h ho t)) := by
  rw [RotationSystem.facePerm_apply, darts_symm, next_darts]

/-- **The faces of the dual graph correspond to the vertices of the surface**: two flags belong to
the same face if and only if they have the same first vertex. -/
theorem sameFace_iff (t t' : Flag K o) :
    (rotationSystem h ho).SameFace (darts h ho t) (darts h ho t') ↔ t.a = t'.a := by
  have := finite_triangles h
  constructor
  · intro h1
    refine (sameCycle_induction (P := fun d => t.a = ((darts h ho).symm d).a) (fun d hd => ?_) h1
      (by rw [Equiv.symm_apply_apply])).trans (by rw [Equiv.symm_apply_apply])
    obtain ⟨s, rfl⟩ := (darts h ho).surjective d
    rw [Equiv.symm_apply_apply] at hd
    rw [facePerm_darts, Equiv.symm_apply_apply]
    exact hd
  · intro ha
    -- two triangles with a common edge at the first vertex
    have step : ∀ {s s' : Flag K o} {x : ι}, s.a = s'.a → s.b = x → s'.c = x →
        (rotationSystem h ho).SameFace (darts h ho s) (darts h ho s') := by
      intro s s' x h1 h2 h3
      have h4 : rot ho (opp h ho s) = s' := by
        have h5 : opp h ho s = rot ho (rot ho s') := ext_ab ho (h2.trans h3.symm) h1
        rw [h5, rot_rot_rot]
      rw [← h4, ← facePerm_darts]
      exact (SameCycle.refl _ _).apply_right
    have key : ∀ {s s' : Flag K o} {x : ι}, s.a = s'.a → (x = s.b ∨ x = s.c) →
        (x = s'.b ∨ x = s'.c) → (rotationSystem h ho).SameFace (darts h ho s) (darts h ho s') := by
      intro s s' x h1 h2 h3
      rcases h2 with rfl | rfl <;> rcases h3 with h3 | h3
      · rw [ext_ab ho h1 h3]
        exact SameCycle.refl _ _
      · exact step h1 rfl h3.symm
      · exact SameCycle.symm (step h1.symm h3.symm rfl)
      · have h4 : rot ho (rot ho s) = rot ho (rot ho s') := ext_ab ho h3 h1
        have h5 := congrArg (rot ho) h4
        rw [rot_rot_rot, rot_rot_rot] at h5
        rw [h5]
        exact SameCycle.refl _ _
    -- the link of the first vertex is connected
    have hv : ({t.a} : Finset ι) ∈ K := K.isRelLowerSet_faces t.mem |>.2
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _)
    have hlink : ∀ s : Flag K o, s.a = t.a → ({s.b} : Finset ι) ∈ link K {t.a} := fun s hs => by
      rw [mem_link_singleton (Finset.singleton_nonempty _), ← hs]
      refine ⟨fun h1 => s.ab (Finset.mem_singleton.1 h1), K.isRelLowerSet_faces s.mem |>.2 ?_
        (by simp)⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    have hconn := (isConnectedComplex_of_isCycleComplex (h.isCycleComplex_link hv)).2 _ _
      (hlink t rfl) (hlink t' ha.symm)
    suffices hs : ∀ y, Relation.ReflTransGen
        (fun a b => ({a, b} : Finset ι) ∈ link K {t.a}) t.b y → ∀ s : Flag K o, t.a = s.a →
          (y = s.b ∨ y = s.c) → (rotationSystem h ho).SameFace (darts h ho t) (darts h ho s) from
      hs _ hconn t' ha (.inl rfl)
    intro y hy
    induction hy with
    | refl => exact fun s h1 h2 => key h1 (.inl rfl) h2
    | @tail y z _ hyz ih =>
      intro s h1 h2
      by_cases hne : y = z
      · exact ih s h1 (hne ▸ h2)
      · -- the triangle with the vertices `t.a`, `y`, `z`
        rw [mem_link_singleton (by simp)] at hyz
        obtain ⟨h3, h4⟩ := hyz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
        obtain ⟨r, hr, hr'⟩ : ∃ r : Flag K o, t.a = r.a ∧
            (y = r.b ∧ z = r.c ∨ y = r.c ∧ z = r.b) := by
          by_cases h5 : o t.a y z
          · exact ⟨⟨t.a, y, z, h4, h3.1, hne, h3.2, h5⟩, rfl, .inl ⟨rfl, rfl⟩⟩
          · have h6 := (ho _ _ _ h4 h3.1 hne h3.2)
            have h7 : o y t.a z := by_contra fun h7 => h5 (h6.2.1.2 h7)
            exact ⟨rot ho ⟨y, t.a, z, by rwa [Finset.insert_comm], Ne.symm h3.1, h3.2, hne, h7⟩,
              rfl, .inr ⟨rfl, rfl⟩⟩
        have h5 : y = r.b ∨ y = r.c := hr'.imp And.left And.left
        have h6 : z = r.b ∨ z = r.c := (hr'.imp And.right And.right).symm
        exact (ih r hr h5).trans (key (hr.symm.trans h1) h6 h2)

end Flag

end TopComb.GrunbaumColoring
