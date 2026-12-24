module

public import TauCeti.AlgebraicTopology.FatRealization
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TopComb.Trisp.Gluing

/-!
# The realization of a trisp

The space of a trisp with gluing data `S` is glued from standard simplices, one `n`-simplex for
every element of `S_n`: the point `t` of the simplex `B_f σ` is identified with the point `f_* t` of
the simplex `σ`, for every order-preserving injection `f`. This is the fat realization of `S` with
discrete sets of simplices (`TopComb.GluingData.Space`). It is homeomorphic to the geometric
realization of the simplicial set `S.toSSet` (`TopComb.GluingData.realizationHomeomorph`), and the
realization of a trisp `X` is homeomorphic to the space glued from its nondegenerate simplices
(`TopComb.trispRealizationHomeomorph`). The homeomorphisms are natural.

The proof compares universal properties: by adjunction, continuous maps from the realization of
`S.toSSet` to a space `Z` are maps of `S` to the singular simplices of `Z`, and these are the
continuous maps from the glued space to `Z`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Definition 2.45.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite TauCeti Convexity

open scoped Simplicial

namespace TopComb

namespace GluingData

variable {S T : GluingData.{u}}

/-- Gluing data as a semisimplicial space with discrete spaces of simplices. -/
def discrete (S : GluingData.{u}) : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u} := S ⋙ TopCat.discrete

/-- **The space of a trisp**, glued from standard simplices according to the gluing data. -/
def Space (S : GluingData.{u}) : TopCat.{u} := fatRealization S.discrete

/-- The point with barycentric coordinates `t` in the simplex `s`. -/
def point {n : ℕ} (s : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) : S.Space :=
  fatRealization.ι S.discrete ⦋n⦌ₛ (s, ULift.up t)

theorem continuous_point {n : ℕ} (s : S.Simplex n) : Continuous (point s) :=
  (fatRealization.ι S.discrete ⦋n⦌ₛ).continuous.comp
    (continuous_const.prodMk continuous_uliftUp)

/-- The gluing: the point `t` of the face `B_f s` is the point `f_* t` of `s`. -/
theorem point_face {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n)
    (t : StdSimplex ℝ (Fin (m + 1))) :
    point (face f s) t = point s (StdSimplex.map f.toOrderHom t) := by
  refine (fatRealization.ι_map S.discrete (faceHom f) s (ULift.up t)).trans ?_
  exact congrArg (fun g : ⦋m⦌ ⟶ ⦋n⦌ => point s (StdSimplex.map g.toOrderHom t))
    (operator_faceHom f)

theorem exists_point (z : S.Space) : ∃ (n : ℕ) (s : S.Simplex n) (t : _), point s t = z := by
  obtain ⟨⟨n⟩, s, ⟨t⟩, h⟩ := fatRealization.ι_jointly_surjective S.discrete z
  exact ⟨n, s, t, h⟩

/-- A map out of the space of a trisp is continuous exactly when it is continuous on every
simplex. -/
theorem space_continuous_iff {Z : Type*} [TopologicalSpace Z] {g : S.Space → Z} :
    Continuous g ↔ ∀ (n : ℕ) (s : S.Simplex n), Continuous fun t => g (point s t) := by
  refine (fatRealization.continuous_iff S.discrete).trans ?_
  constructor
  · intro h n s
    exact (h ⦋n⦌ₛ).comp (continuous_const.prodMk continuous_uliftUp)
  · rintro h ⟨n⟩
    have : DiscreteTopology (S.discrete.obj (op ⦋n⦌ₛ)) :=
      inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (S.obj (op ⦋n⦌ₛ))))
    rw [continuous_prod_of_discrete_left]
    exact fun s => (h n s).comp continuous_uliftDown

/-- A set in the space of a trisp is closed exactly when its part in every simplex is closed. -/
theorem space_isClosed_iff {A : Set S.Space} :
    IsClosed A ↔ ∀ (n : ℕ) (s : S.Simplex n), IsClosed (point s ⁻¹' A) := by
  refine ⟨fun h n s => h.preimage (continuous_point s), fun h => ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_continuous_mem, space_continuous_iff]
  exact fun n s => isOpen_iff_continuous_mem.mp (h n s).isOpen_compl

/-- Continuous maps out of the space of a trisp that agree on all simplices are equal. -/
theorem space_hom_ext {Z : TopCat} {g h : S.Space ⟶ Z}
    (H : ∀ (n : ℕ) (s : S.Simplex n) (t : _), g (point s t) = h (point s t)) : g = h := by
  ext z
  obtain ⟨n, s, t, rfl⟩ := exists_point z
  exact H n s t

/-- **Universal property of the gluing**: maps of the simplices that are compatible with the gluing
maps define a continuous map. -/
def spaceDesc {Z : TopCat.{u}} (g : ∀ n : ℕ, S.Simplex n → C(StdSimplex ℝ (Fin (n + 1)), Z))
    (hg : ∀ (m n : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) (t : _),
      g m (face f s) t = g n s (StdSimplex.map f.toOrderHom t)) : S.Space ⟶ Z :=
  TopCat.ofHom <| fatRealization.desc (X := S.discrete) (Z := Z)
    (fun n => ⟨fun p => g n.len p.1 p.2.down, by
      have : DiscreteTopology (S.discrete.obj (op n)) :=
        inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (S.obj (op n))))
      rw [continuous_prod_of_discrete_left]
      exact fun s => (g n.len s).continuous.comp continuous_uliftDown⟩)
    fun m n f s t => by
      refine (congrArg (fun x => g m.len x t.down) (map_op_eq_face f s)).trans ?_
      exact hg m.len n.len (operator f) s t.down

@[simp]
theorem spaceDesc_point {Z : TopCat.{u}}
    (g : ∀ n : ℕ, S.Simplex n → C(StdSimplex ℝ (Fin (n + 1)), Z))
    (hg : ∀ (m n : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) (t : _),
      g m (face f s) t = g n s (StdSimplex.map f.toOrderHom t)) {n : ℕ} (s : S.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) : spaceDesc g hg (point s t) = g n s t :=
  fatRealization.desc_ι (X := S.discrete) _ _ ⦋n⦌ₛ (s, ULift.up t)

/-- The map of spaces induced by a map of gluing data. -/
def spaceMap (φ : S ⟶ T) : S.Space ⟶ T.Space :=
  spaceDesc (fun n s => ⟨point (S := T) (φ.app (op ⦋n⦌ₛ) s), continuous_point _⟩)
    fun m n f _ s t => by
      refine (congrArg (point · t) (app_face φ f s)).trans ?_
      exact point_face f _ t

@[simp]
theorem spaceMap_point (φ : S ⟶ T) {n : ℕ} (s : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    spaceMap φ (point s t) = point (φ.app (op ⦋n⦌ₛ) s) t :=
  spaceDesc_point _ _ s t

/-! ### Comparison with the realization of the simplicial set -/

/-- The characteristic maps, as a map to the singular simplices of the space. -/
def toSingular (S : GluingData.{u}) : S ⟶ restrict (TopCat.toSSet.obj S.Space) where
  app n := ↾fun s : S.Simplex n.unop.len =>
    (TopCat.toSSetObjEquiv S.Space (op ⦋n.unop.len⦌)).symm ⟨point s, continuous_point s⟩
  naturality m n f := by
    ext s
    apply (TopCat.toSSetObjEquiv S.Space (op ⦋n.unop.len⦌)).injective
    ext t
    exact (congrArg (point · t) (map_op_eq_face f.unop s)).trans (point_face (operator f.unop) s t)

/-- The map from the realization of `S.toSSet` to the glued space. -/
def fromRealization (S : GluingData.{u}) : |S.toSSet| ⟶ S.Space :=
  (sSetTopAdj.homEquiv _ _).symm (desc S.toSingular)

@[simp]
theorem fromRealization_toTopObjMk {n : ℕ} (s : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    fromRealization S (SSet.toTopObjMk (ofSimplex s) t) = point s t := by
  rw [SSet.apply_toTopObjMk, fromRealization, Equiv.apply_symm_apply, desc_ofSimplex]
  rfl

/-- The map from the glued space to the realization of `S.toSSet`. -/
def toRealization (S : GluingData.{u}) : S.Space ⟶ |S.toSSet| :=
  spaceDesc (fun _ s => ⟨SSet.toTopObjMk (ofSimplex s), SSet.continuous_toTopObjMk _⟩)
    fun m n f _ s t => by
      change SSet.toTopObjMk (ofSimplex (face f s)) t = _
      rw [← toSSet_map_ofSimplex, SSet.toTopObjMk_map]
      rfl

@[simp]
theorem toRealization_point {n : ℕ} (s : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    toRealization S (point s t) = SSet.toTopObjMk (ofSimplex s) t :=
  spaceDesc_point _ _ s t

/-- Continuous maps out of the realization of `S.toSSet` that agree on the simplices of `S` are
equal. -/
theorem realization_hom_ext {Z : TopCat.{u}} {g h : |S.toSSet| ⟶ Z}
    (H : ∀ (n : ℕ) (s : S.Simplex n) (t : _),
      g (SSet.toTopObjMk (ofSimplex s) t) = h (SSet.toTopObjMk (ofSimplex s) t)) : g = h := by
  refine SSet.toTop_hom_ext fun n x w => ?_
  obtain ⟨a, p, _, s, rfl⟩ := exists_mk x
  rw [← map_op_ofSimplex, SSet.toTopObjMk_map]
  exact H a s _

/-- The glued space is isomorphic to the realization of the simplicial set. -/
def realizationIso (S : GluingData.{u}) : S.Space ≅ |S.toSSet| where
  hom := toRealization S
  inv := fromRealization S
  hom_inv_id := space_hom_ext fun _ s t =>
    (congrArg (fromRealization S) (toRealization_point s t)).trans (fromRealization_toTopObjMk s t)
  inv_hom_id := realization_hom_ext fun _ s t =>
    (congrArg (toRealization S) (fromRealization_toTopObjMk s t)).trans (toRealization_point s t)

/-- **The glued space of a trisp is homeomorphic to the geometric realization of its simplicial
set.** -/
def realizationHomeomorph (S : GluingData.{u}) : S.Space ≃ₜ |S.toSSet| :=
  TopCat.homeoOfIso (realizationIso S)

@[simp]
theorem realizationHomeomorph_point {n : ℕ} (s : S.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) :
    realizationHomeomorph S (point s t) = SSet.toTopObjMk (ofSimplex s) t :=
  toRealization_point s t

/-- Every point of the realization of `S.toSSet` lies in a simplex of `S`. -/
theorem exists_toTopObjMk_ofSimplex (z : |S.toSSet|) :
    ∃ (n : ℕ) (s : S.Simplex n) (t : _), SSet.toTopObjMk (ofSimplex s) t = z := by
  obtain ⟨n, s, t, h⟩ := exists_point ((realizationHomeomorph S).symm z)
  exact ⟨n, s, t, by rw [← realizationHomeomorph_point, h, Homeomorph.apply_symm_apply]⟩

/-- The homeomorphism is natural in the gluing data. -/
theorem realizationHomeomorph_naturality (φ : S ⟶ T) (z : S.Space) :
    realizationHomeomorph T (spaceMap φ z) =
      SSet.toTop.map (mapSSet φ) (realizationHomeomorph S z) := by
  obtain ⟨n, s, t, rfl⟩ := exists_point z
  rw [realizationHomeomorph_point, SSet.toTop_map_toTopObjMk, spaceMap_point,
    realizationHomeomorph_point, mapSSet_ofSimplex]

end GluingData

open GluingData

/-- **The realization of a trisp** is homeomorphic to the space glued from its nondegenerate
simplices. -/
def trispRealizationHomeomorph (X : SSet.{u}) [IsTrisp X] : (gluingData X).Space ≃ₜ |X| :=
  (realizationHomeomorph (gluingData X)).trans
    (TopCat.homeoOfIso (SSet.toTop.mapIso (gluingDataIso X)))

@[simp]
theorem trispRealizationHomeomorph_point (X : SSet.{u}) [IsTrisp X] {n : ℕ}
    (x : (gluingData X).Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    trispRealizationHomeomorph X (point x t) = SSet.toTopObjMk (val x) t := by
  refine (congrArg (SSet.toTop.map (gluingDataHom X)) (realizationHomeomorph_point x t)).trans ?_
  refine (SSet.toTop_map_toTopObjMk (gluingDataHom X) (ofSimplex x) t).trans ?_
  rw [gluingDataHom_ofSimplex]

end TopComb
