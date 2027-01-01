module

public import TopComb.GrunbaumColoring.RotationSystems
public import TopComb.TriangulatedSurfaces.Orientation

/-!
# The dual triangulation of a polyhedral embedding of a cubic graph

The dual of an embedded cubic graph has the faces as vertices and one triangle for each vertex of
the graph. If the embedding is polyhedral, then the dual is a simplicial complex that triangulates
the surface.

* `TopComb.GrunbaumColoring.RotationSystem.dualComplex`: the dual complex; a set of faces is a
  simplex if the faces have a common vertex.
* `TopComb.GrunbaumColoring.RotationSystem.isTriangulatedSurface_dualComplex`,
  `TopComb.GrunbaumColoring.RotationSystem.isConnectedComplex_dualComplex`,
  `TopComb.GrunbaumColoring.RotationSystem.isOrientable_dualComplex`: **the dual of a polyhedral
  embedding of a connected cubic graph is a connected orientable triangulated closed surface.**

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 1.
-/

@[expose] public section

open Equiv.Perm PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace TopComb.GrunbaumColoring.RotationSystem

variable {V : Type*} {G : SimpleGraph V} (R : RotationSystem G)

noncomputable instance : DecidableEq R.Face := Classical.decEq _

/-- The **dual complex** of an embedded graph: its vertices are the faces of the embedding, and a
set of faces is a simplex if the faces have a common vertex. -/
def dualComplex : PreAbstractSimplicialComplex R.Face where
  faces := {σ | σ.Nonempty ∧ ∃ v, ∀ F ∈ σ, v ∈ R.faceVertices F}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, hσ.2.imp fun _ hv F hF => hv F (hτσ hF)⟩⟩

variable {R}

theorem mem_dualComplex {σ : Finset R.Face} :
    σ ∈ R.dualComplex ↔ σ.Nonempty ∧ ∃ v, ∀ F ∈ σ, v ∈ R.faceVertices F := Iff.rfl

theorem singleton_mem_dualComplex (F : R.Face) : {F} ∈ R.dualComplex := by
  obtain ⟨d, rfl⟩ := exists_face_eq F
  refine ⟨Finset.singleton_nonempty _, d.fst, fun F hF => ?_⟩
  rw [Finset.mem_singleton.1 hF]
  exact ⟨d, rfl, rfl⟩

variable [Finite V]

instance : Finite R.Face := Quotient.finite _

/-- The three faces at a vertex of a cubic graph. -/
theorem mem_faceVertices_iff (hG : IsCubic G) (d : G.Dart) (F : R.Face) :
    d.fst ∈ R.faceVertices F ↔
      F = R.face d ∨ F = R.face (R.next d) ∨ F = R.face (R.next (R.next d)) := by
  obtain ⟨-, -, -, h4⟩ := R.cubic_darts hG d
  constructor
  · rintro ⟨d', rfl, h1⟩
    rcases h4 d' h1 with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨d, rfl, rfl⟩
    · exact ⟨_, rfl, R.fst_next _⟩
    · exact ⟨_, rfl, (R.fst_next _).trans (R.fst_next _)⟩

/-- The face of the dart before `d` in the cyclic order. -/
theorem face_symm_next_next (hG : IsCubic G) (d : G.Dart) :
    R.face (R.next (R.next d)).symm = R.face d := by
  rw [← face_next, (R.cubic_darts hG d).2.2.1]

section Polyhedral

variable (hG : IsCubic G) (h1 : R.FacesAreCycles) (h2 : R.FacesShareAtMostOneEdge)

include hG h1 h2

omit hG h2 in
/-- The boundary of a face, as a cyclic sequence of at least three darts. -/
theorem exists_boundary (F : R.Face) : ∃ (m : ℕ) (a : Fin (m + 3) → G.Dart), Function.Injective a ∧
    (∀ j, a (j + 1) = R.facePerm (a j)) ∧ ∀ d, R.face d = F ↔ ∃ j, a j = d := by
  obtain ⟨d, rfl⟩ := exists_face_eq F
  have hper : d ∈ Function.periodicPts R.facePerm :=
    Function.mk_mem_periodicPts (orderOf_pos R.facePerm) (by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
        pow_orderOf_eq_one]
      rfl)
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hfix := Function.isPeriodicPt_minimalPeriod R.facePerm d
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := R.facePerm) (x := d)
  generalize Function.minimalPeriod R.facePerm d = N at hpos hfix hinj
  have hN1 : N ≠ 1 := by
    rintro rfl
    have h3 : R.facePerm d = d := hfix
    have h4 := congrArg (fun d => d.fst) h3
    rw [R.fst_facePerm] at h4
    exact d.snd_ne_fst h4
  have hN2 : N ≠ 2 := by
    rintro rfl
    have h3 : R.facePerm (R.facePerm d) = d := hfix
    have h4 := congrArg (fun d => d.fst) h3
    rw [R.fst_facePerm] at h4
    have h5 : R.facePerm d = d.symm :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (R.fst_facePerm d) h4)
    refine h1.2 d ?_
    rw [← h5]
    exact (SameCycle.refl _ _).apply_right
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  refine ⟨m, fun j => R.facePerm^[j.val] d, fun i j hij => Fin.ext (hinj i.2 j.2 hij),
    fun j => ?_, fun e => ?_⟩
  · have h3 : (j + 1).val = (j.val + 1) % (m + 3) := Fin.val_add j 1
    change R.facePerm^[(j + 1).val] d = R.facePerm (R.facePerm^[j.val] d)
    rw [h3, hfix.iterate_mod_apply, Function.iterate_succ_apply']
  · rw [face_eq_iff]
    constructor
    · intro h3
      obtain ⟨n, rfl⟩ := h3.symm.exists_nat_pow_eq
      refine ⟨⟨n % (m + 3), Nat.mod_lt _ (by omega)⟩, ?_⟩
      rw [← Equiv.Perm.iterate_eq_pow]
      exact hfix.iterate_mod_apply n
    · rintro ⟨j, rfl⟩
      beta_reduce
      rw [Equiv.Perm.iterate_eq_pow]
      exact sameCycle_pow_left.2 (SameCycle.refl _ _)

/-- **The dual complex is a triangulated closed surface.** The link of a face is the cycle of its
neighbouring faces. -/
theorem isTriangulatedSurface_dualComplex : IsTriangulatedSurface R.dualComplex := by
  rw [h1.shareAtMostOneEdge_iff] at h2
  refine ⟨Set.toFinite _, fun F _ => ?_⟩
  obtain ⟨m, a, ha, ha', haF⟩ := exists_boundary h1 F
  have hF : ∀ j, R.face (a j) = F := fun j => (haF _).2 ⟨j, rfl⟩
  have hne : ∀ j, R.face (a j).symm ≠ F := fun j h3 =>
    h1.2 (a j) (face_eq_iff.1 ((hF j).trans h3.symm))
  refine ⟨m, fun j => R.face (a j).symm, fun i j hij => ha ?_, fun σ => ?_⟩
  · exact h2 _ _ (face_eq_iff.1 ((hF i).trans (hF j).symm)) (face_eq_iff.1 hij)
  -- the faces at the vertex between two consecutive darts of the boundary
  have key : ∀ j F', (a (j + 1)).fst ∈ R.faceVertices F' ↔
      F' = F ∨ F' = R.face (a (j + 1)).symm ∨ F' = R.face (a j).symm := fun j F' => by
    have h3 : R.next (R.next (a (j + 1))) = (a j).symm := by
      refine R.next.injective ?_
      rw [(R.cubic_darts hG _).2.2.1, ha', facePerm_apply]
    rw [mem_faceVertices_iff hG, hF, face_next, h3]
  by_cases hσ : σ.Nonempty
  swap
  · exact iff_of_false (fun h3 => hσ ((link _ _).isRelLowerSet_faces h3).1) fun h3 => hσ h3.1
  rw [mem_link_singleton hσ, and_iff_right hσ, mem_dualComplex]
  constructor
  · rintro ⟨h3, -, v, hv⟩
    obtain ⟨d, hd, rfl⟩ := hv F (Finset.mem_insert_self _ _)
    obtain ⟨j, rfl⟩ := (haF d).1 hd
    refine ⟨j - 1, fun F' hF' => ?_⟩
    have h4 := hv F' (Finset.mem_insert_of_mem hF')
    have h5 := key (j - 1) F'
    rw [sub_add_cancel] at h5
    beta_reduce
    rw [sub_add_cancel, Finset.mem_insert, Finset.mem_singleton]
    exact ((h5.1 h4).resolve_left fun h6 => h3 (h6 ▸ hF')).symm
  · rintro ⟨j, hj⟩
    have h3 : ∀ F' ∈ σ, F' = R.face (a j).symm ∨ F' = R.face (a (j + 1)).symm := fun F' hF' => by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hj hF'
    refine ⟨fun h4 => ?_, Finset.insert_nonempty _ _, (a (j + 1)).fst, fun F' hF' => ?_⟩
    · rcases h3 F h4 with h5 | h5 <;> exact hne _ h5.symm
    · rw [key]
      rcases Finset.mem_insert.1 hF' with h4 | h4
      · exact .inl h4
      · exact .inr (h3 F' h4).symm

/-! ### Orientation -/

omit [Finite V] hG in
/-- A dart is determined by its face and the face of the next dart. -/
theorem eq_of_face_next {d d' : G.Dart} (h3 : R.face d = R.face d')
    (h4 : R.face (R.next d) = R.face (R.next d')) : d = d' := by
  rw [face_next, face_next] at h4
  exact h1.shareAtMostOneEdge_iff.1 h2 d d' (face_eq_iff.1 h3) (face_eq_iff.1 h4)

/-- The three faces at a vertex do not occur in the opposite cyclic order at any vertex. -/
theorem not_face_next_reversed {d d' : G.Dart} (h3 : R.face d' = R.face (R.next d))
    (h4 : R.face (R.next d') = R.face d)
    (h5 : R.face (R.next (R.next d')) = R.face (R.next (R.next d))) : False := by
  have key := h1.shareAtMostOneEdge_iff.1 h2
  -- the common edge of the first two faces
  have h6 : d' = d.symm := key _ _ (face_eq_iff.1 (h3.trans (face_next d)))
    (face_eq_iff.1 (by rw [← face_next, h4, d.symm_symm]))
  -- the common edge of the first and the third face
  have h7 : R.next d' = (R.next (R.next d)).symm := key _ _
    (face_eq_iff.1 (h4.trans (face_symm_next_next hG d).symm))
    (face_eq_iff.1 (by rw [← face_next, h5, SimpleGraph.Dart.symm_symm]))
  have h8 := congrArg (fun d => d.fst) h7
  rw [R.fst_next, h6] at h8
  have h9 : (R.next (R.next d)).fst = d.fst := (R.fst_next _).trans (R.fst_next _)
  exact (R.cubic_darts hG d).2.1 (SimpleGraph.Dart.ext _ _ (Prod.ext h9 h8.symm))

/-- The cyclic orders of the faces at the vertices form a coherent orientation of the dual
complex. -/
theorem isCoherentOrientation_dualComplex : IsCoherentOrientation R.dualComplex fun A B C =>
    ∃ d, R.face d = A ∧ R.face (R.next d) = B ∧ R.face (R.next (R.next d)) = C := by
  -- one of the two cyclic orders occurs
  have hrot : ∀ A B C, (∃ d, R.face d = A ∧ R.face (R.next d) = B ∧
      R.face (R.next (R.next d)) = C) → ∃ d, R.face d = B ∧ R.face (R.next d) = C ∧
        R.face (R.next (R.next d)) = A := by
    rintro _ _ _ ⟨d, rfl, rfl, rfl⟩
    exact ⟨R.next d, rfl, rfl, by rw [(R.cubic_darts hG d).2.2.1]⟩
  have hex : ∀ A B C, ({A, B, C} : Finset R.Face) ∈ R.dualComplex → A ≠ B → B ≠ C → A ≠ C →
      (∃ d, R.face d = A ∧ R.face (R.next d) = B ∧ R.face (R.next (R.next d)) = C) ∨
        ∃ d, R.face d = B ∧ R.face (R.next d) = A ∧ R.face (R.next (R.next d)) = C := by
    intro A B C hABC hAB hBC hAC
    obtain ⟨-, v, hv⟩ := hABC
    obtain ⟨d, hd, rfl⟩ := hv A (by simp)
    have hB := (mem_faceVertices_iff hG d B).1 (hv B (by simp))
    have hC := (mem_faceVertices_iff hG d C).1 (hv C (by simp))
    rw [hd] at hB hC
    replace hB := hB.resolve_left hAB.symm
    replace hC := hC.resolve_left hAC.symm
    rcases hB with hB | hB <;> rcases hC with hC | hC
    · exact absurd (hB.trans hC.symm) hBC
    · exact .inl ⟨d, hd, hB.symm, hC.symm⟩
    · exact .inr (hrot _ _ _ (hrot _ _ _ ⟨d, hd, hC.symm, hB.symm⟩))
    · exact absurd (hB.trans hC.symm) hBC
  have hnot : ∀ A B C, (∃ d, R.face d = A ∧ R.face (R.next d) = B ∧
      R.face (R.next (R.next d)) = C) → ¬ ∃ d, R.face d = B ∧ R.face (R.next d) = A ∧
        R.face (R.next (R.next d)) = C := by
    rintro _ _ _ ⟨d, rfl, rfl, rfl⟩ ⟨d', h3, h4, h5⟩
    exact not_face_next_reversed hG h1 h2 h3 h4 h5
  have huniq : ∀ A B C D, (∃ d, R.face d = A ∧ R.face (R.next d) = B ∧
      R.face (R.next (R.next d)) = C) → (∃ d, R.face d = A ∧ R.face (R.next d) = B ∧
        R.face (R.next (R.next d)) = D) → C = D := by
    rintro _ _ _ _ ⟨d, rfl, rfl, rfl⟩ ⟨d', h3, h4, h5⟩
    rw [← h5, eq_of_face_next h1 h2 h3 h4]
  intro A B C hABC hAB hBC hAC
  refine ⟨⟨hrot A B C, fun h3 => hrot _ _ _ (hrot _ _ _ h3)⟩,
    ⟨hnot A B C, fun h3 => (hex A B C hABC hAB hBC hAC).resolve_right h3⟩,
    fun D hD hDA hDB hDC => ⟨fun h3 h4 => hDC (huniq A B C D h3 h4).symm, fun h3 => ?_⟩⟩
  by_contra h4
  exact hDC (huniq B A D C ((hex A B D hD hAB hDB.symm hDA.symm).resolve_left h3)
    ((hex A B C hABC hAB hBC hAC).resolve_left h4))

theorem isOrientable_dualComplex : IsOrientable R.dualComplex :=
  ⟨_, isCoherentOrientation_dualComplex hG h1 h2⟩

end Polyhedral

omit [Finite V] in
/-- The dual complex of a connected graph is connected. -/
theorem isConnectedComplex_dualComplex (hG : IsCubic G) (hc : G.Connected) :
    IsConnectedComplex R.dualComplex := by
  have h3 : ∀ {F F' : R.Face} {v : V}, v ∈ R.faceVertices F → v ∈ R.faceVertices F' →
      ({F, F'} : Finset R.Face) ∈ R.dualComplex := fun {F F' v} hv hv' =>
    ⟨Finset.insert_nonempty _ _, v, fun F'' hF'' => by
      rcases Finset.mem_insert.1 hF'' with rfl | hF''
      · exact hv
      · rwa [Finset.mem_singleton.1 hF'']⟩
  have h4 : ∀ v w (_ : G.Walk v w) (F F' : R.Face), v ∈ R.faceVertices F →
      w ∈ R.faceVertices F' →
        Relation.ReflTransGen (fun A B => ({A, B} : Finset R.Face) ∈ R.dualComplex) F F' := by
    intro v w p
    induction p with
    | nil => exact fun F F' hv hv' => .single (h3 hv hv')
    | @cons a b c hab p ih =>
      intro F F' hv hv'
      let d : G.Dart := ⟨(a, b), hab⟩
      exact .head (h3 hv ⟨d, rfl, rfl⟩)
        (ih (R.face d) F' ⟨R.facePerm d, face_facePerm d, R.fst_facePerm d⟩ hv')
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨w, hw⟩ : (G.neighborSet v).Nonempty := by
    rw [← Set.ncard_pos (hG.finite_neighborSet v), hG v]
    decide
  refine ⟨⟨R.face ⟨(v, w), hw⟩, singleton_mem_dualComplex _⟩, fun F F' _ _ => ?_⟩
  obtain ⟨d, rfl⟩ := exists_face_eq F
  obtain ⟨d', rfl⟩ := exists_face_eq F'
  obtain ⟨p⟩ := hc.preconnected d.fst d'.fst
  exact h4 _ _ p _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩

end TopComb.GrunbaumColoring.RotationSystem
