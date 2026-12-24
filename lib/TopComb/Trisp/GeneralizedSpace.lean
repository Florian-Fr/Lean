module

public import TopComb.Trisp.GeneralizedComplex

/-!
# The space of a generalized simplicial complex

The space of a generalized simplicial complex `K` is glued from one closed simplex for each cell
`σ`, namely the simplex of the convex combinations of the vertices of `σ`; if `σ` is a face of `τ`,
then the simplex of `σ` is glued to the corresponding subsimplex of the simplex of `τ`
(`TopComb.GeneralizedComplex.Space`). No order of the vertices is used. For every linear order of
the vertices, the space of the resulting trisp is homeomorphic to the space of `K`
(`TopComb.GeneralizedComplex.spaceHomeomorph`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Definition 2.41 and Section 2.3.1.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Convexity Topology

open scoped Simplicial

namespace TopComb

namespace GeneralizedComplex

open GluingData

variable {V : Type u} (K : GeneralizedComplex V)

/-- The disjoint union of the closed simplices of the cells. -/
abbrev PreSpace : Type u := Σ σ : K.Cell, StdSimplex ℝ (K.vert σ)

/-- The elementary identifications: a point of the simplex of a face `σ` of `τ` is identified with
the point of the simplex of `τ` with the same coordinates. -/
inductive Glue : K.PreSpace → K.PreSpace → Prop where
  | of_le (σ τ : K.Cell) (h : σ ≤ τ) (t : StdSimplex ℝ (K.vert σ)) :
      Glue ⟨σ, t⟩ ⟨τ, t.map (Set.inclusion (K.vert_mono h))⟩

/-- **The space of a generalized simplicial complex**, glued from the simplices of the cells. -/
def Space : Type u := Quot K.Glue

instance : TopologicalSpace K.Space := inferInstanceAs (TopologicalSpace (Quot K.Glue))

variable {K}

/-- The point of the space given by a point of the simplex of a cell. -/
def cellPoint (σ : K.Cell) (t : StdSimplex ℝ (K.vert σ)) : K.Space := Quot.mk _ ⟨σ, t⟩

theorem continuous_cellPoint (σ : K.Cell) : Continuous (cellPoint σ) :=
  continuous_quot_mk.comp continuous_sigmaMk

theorem cellPoint_map {σ τ : K.Cell} (h : σ ≤ τ) (t : StdSimplex ℝ (K.vert σ)) :
    cellPoint τ (t.map (Set.inclusion (K.vert_mono h))) = cellPoint σ t :=
  (Quot.sound (Glue.of_le σ τ h t)).symm

section Order

variable [LinearOrder V] {n : ℕ}

/-- The increasing enumeration of the vertices of a cell, as a bijection. -/
def enumEquiv (σ : K.CellOfDim n) : Fin (n + 1) ≃ K.vert σ.1 :=
  Equiv.ofBijective (fun i => ⟨enum σ i, (range_enum σ).subset (Set.mem_range_self i)⟩)
    ⟨fun _ _ h => (enum σ).injective (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
      obtain ⟨i, rfl⟩ := (range_enum σ).superset hv
      exact ⟨i, rfl⟩⟩

@[simp]
theorem coe_enumEquiv (σ : K.CellOfDim n) (i : Fin (n + 1)) :
    (enumEquiv σ i : V) = enum σ i := rfl

theorem inclusion_enumEquiv_face {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : K.gluing.Simplex n)
    (i : Fin (m + 1)) : Set.inclusion (K.vert_mono (face_le f s)) (enumEquiv (cell (face f s)) i) =
      enumEquiv (cell s) (f.toOrderHom i) :=
  Subtype.ext (congrFun (enum_face f s) i)

variable (K) in
/-- The map from the space of the trisp to the space of the complex. -/
def ofTrispSpace : K.gluing.Space ⟶ TopCat.of K.Space :=
  spaceDesc (fun _ s => ⟨fun t => cellPoint (cell s).1 (t.map (enumEquiv (cell s))),
      (continuous_cellPoint _).comp (StdSimplex.continuous_map ℝ _)⟩)
    fun m n f _ s t => by
      refine (cellPoint_map (face_le f s) _).symm.trans
        (congrArg (cellPoint (cell s).1) ?_)
      refine (StdSimplex.map_map _ _ _).trans (Eq.trans ?_ (StdSimplex.map_map _ _ _).symm)
      exact congrArg (fun g => t.map g) (funext fun i => inclusion_enumEquiv_face f s i)

theorem ofTrispSpace_point (s : K.gluing.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    ofTrispSpace K (point s t) = cellPoint (cell s).1 (t.map (enumEquiv (cell s))) :=
  spaceDesc_point _ _ s t

/-- The point of the space of the trisp given by a point of the simplex of a cell. -/
def trispPoint (σ : K.Cell) (t : StdSimplex ℝ (K.vert σ)) : K.gluing.Space :=
  point (K.cellEquivSigma σ).2 (t.map (enumEquiv (cell (K.cellEquivSigma σ).2)).symm)

theorem trispPoint_eq (s : K.gluing.Simplex n) (t : StdSimplex ℝ (K.vert (cell s).1)) :
    trispPoint (cell s).1 t = point s (t.map (enumEquiv (cell s)).symm) := by
  obtain ⟨σ, h⟩ := s
  obtain rfl : n = (K.vert σ).card - 1 := by
    have h : (K.vert σ).card = n + 1 := h
    omega
  rfl

theorem trispPoint_map {σ τ : K.Cell} (h : σ ≤ τ) (t : StdSimplex ℝ (K.vert σ)) :
    trispPoint τ (t.map (Set.inclusion (K.vert_mono h))) = trispPoint σ t := by
  obtain ⟨⟨n, s⟩, rfl⟩ := K.cellEquivSigma.symm.surjective τ
  obtain ⟨⟨m, r⟩, rfl⟩ := K.cellEquivSigma.symm.surjective σ
  obtain ⟨f, _, rfl⟩ := (le_iff_exists_face r s).mp h
  refine (trispPoint_eq s _).trans (Eq.trans ?_ (trispPoint_eq (face f s) t).symm)
  refine Eq.trans ?_ (point_face f s _).symm
  refine congrArg (point s) ((StdSimplex.map_map _ _ _).trans
    (Eq.trans ?_ (StdSimplex.map_map _ _ _).symm))
  refine congrArg (fun g => t.map g) (funext fun v => ?_)
  obtain ⟨i, rfl⟩ := (enumEquiv (cell (face f s))).surjective v
  refine (Equiv.symm_apply_eq _).mpr ((inclusion_enumEquiv_face f s i).trans ?_)
  exact congrArg (fun j => enumEquiv (cell s) (f.toOrderHom j))
    ((enumEquiv (cell (face f s))).symm_apply_apply i).symm

variable (K) in
/-- The map from the space of the complex to the space of the trisp. -/
def toTrispSpace : K.Space → K.gluing.Space :=
  Quot.lift (fun x => trispPoint x.1 x.2) (by
    rintro _ _ ⟨σ, τ, h, t⟩
    exact (trispPoint_map h t).symm)

variable (K) in
theorem continuous_toTrispSpace : Continuous (toTrispSpace K) :=
  continuous_quot_lift _ (continuous_sigma fun σ =>
    (continuous_point (K.cellEquivSigma σ).2).comp
      (StdSimplex.continuous_map ℝ (enumEquiv (cell (K.cellEquivSigma σ).2)).symm))

variable (K) in
/-- **The space of the trisp** of a generalized simplicial complex with ordered vertices is
homeomorphic to the space of the complex. -/
def spaceHomeomorph : K.gluing.Space ≃ₜ K.Space where
  toFun := ofTrispSpace K
  invFun := toTrispSpace K
  left_inv z := by
    obtain ⟨n, s, t, rfl⟩ := exists_point z
    refine (congrArg (toTrispSpace K) (ofTrispSpace_point s t)).trans ?_
    refine (trispPoint_eq s _).trans (congrArg (point s) ((StdSimplex.map_map _ _ _).trans ?_))
    exact (congrArg (fun g => t.map g) (Equiv.symm_comp_self _)).trans (StdSimplex.map_id t)
  right_inv z := by
    obtain ⟨⟨σ, t⟩, rfl⟩ := Quot.exists_rep z
    refine (ofTrispSpace_point _ _).trans
      (congrArg (cellPoint σ) ((StdSimplex.map_map _ _ _).trans ?_))
    exact (congrArg (fun g => t.map g) (Equiv.self_comp_symm _)).trans (StdSimplex.map_id t)
  continuous_toFun := (ofTrispSpace K).hom.continuous
  continuous_invFun := continuous_toTrispSpace K

/-- The homeomorphism identifies the simplices along the increasing enumeration of the vertices. -/
theorem spaceHomeomorph_point (s : K.gluing.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    spaceHomeomorph K (point s t) = cellPoint (cell s).1 (t.map (enumEquiv (cell s))) :=
  ofTrispSpace_point s t

/-- The two maps between the spaces are inverse to each other on cells. -/
theorem spaceHomeomorph_trispPoint (σ : K.Cell) (t : StdSimplex ℝ (K.vert σ)) :
    spaceHomeomorph K (trispPoint σ t) = cellPoint σ t :=
  (spaceHomeomorph K).apply_symm_apply (cellPoint σ t)

end Order

/-- Each closed simplex is mapped injectively to the space of a generalized simplicial complex. -/
theorem injective_cellPoint (σ : K.Cell) : Function.Injective (cellPoint σ) := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  intro t t' h
  rw [← spaceHomeomorph_trispPoint, ← spaceHomeomorph_trispPoint] at h
  exact StdSimplex.map_injective (enumEquiv (cell (K.cellEquivSigma σ).2)).symm.injective
    (gluing_isRegular.injective_point _ ((spaceHomeomorph K).injective h))

end GeneralizedComplex

end TopComb
