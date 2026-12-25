module

public import TopComb.WreathSquare.Cohomology
public import TopComb.Index.SphereDegree

@[expose] public section

/-!
# The diagonal `X × ℝP^k → (X × X × S^k)/±`

* `WreathSquare.diagonal X k : X × ℝP^k → WreathSquare X k`, `(x, [s]) ↦ [x, x, s]`, is covered by
  the map `Cover.diagonal X k : X × S^k → X × X × S^k`, `(x, s) ↦ (x, x, s)`, which commutes with
  the involutions `(x, s) ↦ (x, -s)` and `(x, y, s) ↦ (y, x, -s)`. It is a map over `ℝP^k`
  (`toProjective_diagonal`) and an embedding with closed image if `X` is compact and Hausdorff
  (`isClosedEmbedding_diagonal`).
* It is natural in `X` (`map_comp_diagonal`) and for odd maps `ι : S^k → S^l`
  (`mapSphere_comp_diagonal`), where `projectiveMap ι : ℝP^k → ℝP^l` is the induced map.
* `pull_diagonal_firstClass`: the class `f` of the double cover restricts to the pullback of the
  generator of `H¹(ℝP^k; 𝔽₂)`.
* `inclusion X k : WreathSquare X k → WreathSquare X (k + 1)` is the inclusion induced by the
  equator `S^k ⊂ S^{k+1}`, with `inclusion_comp_diagonal`, `inclusion_comp_fibre`,
  `map_comp_inclusion` and `pull_inclusion_firstClass`.
-/

noncomputable section

namespace TopComb.WreathSquare

open Height Height.DoubleCover Topology Examples
open TopComb.Postnikov (pull pull_comp)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k l m : ℕ}

/-! ### Maps of projective spaces -/

theorem projection_eq_projection_iff {s t : Sphere k} :
    projection k s = projection k t ↔ s = t ∨ s = -t :=
  TauCeti.RealProjectiveSpace.mk_eq_mk_iff k s t

theorem projection_neg (s : Sphere k) : projection k (-s) = projection k s :=
  TauCeti.RealProjectiveSpace.mk_neg k s

theorem exists_projection (q : RP k) : ∃ s, projection k s = q :=
  TauCeti.RealProjectiveSpace.mk_surjective k q

theorem isOpenQuotientMap_projection (k : ℕ) : IsOpenQuotientMap (projection k) where
  surjective := TauCeti.RealProjectiveSpace.mk_surjective k
  continuous := (projection k).continuous
  isOpenMap := (Geometry.antipodal_principal k).isCoveringMap.isLocalHomeomorph.isOpenMap

theorem factorsThrough_projection {ι : C(Sphere k, Sphere l)} (hι : ∀ s, ι (-s) = -ι s) :
    Function.FactorsThrough ((projection l).comp ι) (projection k) := fun s t h ↦ by
  rcases projection_eq_projection_iff.mp h with rfl | rfl
  · rfl
  · exact (congrArg (projection l) (hι t)).trans (projection_neg (ι t))

/-- The map `[s] ↦ [ι s]` of projective spaces induced by an odd map `ι` of spheres. -/
def projectiveMap (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) : C(RP k, RP l) :=
  (isOpenQuotientMap_projection k).isQuotientMap.lift _ (factorsThrough_projection hι)

@[simp] theorem projectiveMap_projection (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s)
    (s : Sphere k) : projectiveMap ι hι (projection k s) = projection l (ι s) :=
  DFunLike.congr_fun ((isOpenQuotientMap_projection k).isQuotientMap.lift_comp _
    (factorsThrough_projection hι)) s

/-- The projection `X × S^k → X × ℝP^k`. -/
theorem isOpenQuotientMap_prod_projection (X : Type) [TopologicalSpace X] (k : ℕ) :
    IsOpenQuotientMap ((ContinuousMap.id X).prodMap (projection k)) :=
  IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_projection k)

/-! ### The diagonal -/

/-- The map `X × S^k → X × X × S^k`, `(x, s) ↦ (x, x, s)`. -/
def Cover.diagonal (X : Type) [TopologicalSpace X] (k : ℕ) : C(X × Sphere k, Cover X k) :=
  ⟨fun p ↦ ((p.1, p.1, p.2) : X × X × Sphere k), by fun_prop⟩

@[simp] theorem Cover.diagonal_apply (x : X) (s : Sphere k) :
    Cover.diagonal X k (x, s) = (x, x, s) := rfl

theorem Cover.diagonal_neg (x : X) (s : Sphere k) :
    Cover.diagonal X k (x, -s) = (-1 : ℤˣ) • Cover.diagonal X k (x, s) := rfl

theorem factorsThrough_diagonal : Function.FactorsThrough (mk.comp (Cover.diagonal X k))
    ((ContinuousMap.id X).prodMap (projection k)) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk_inj.mp h
  obtain rfl : x = y := h1
  rcases projection_eq_projection_iff.mp h2 with rfl | rfl
  · rfl
  · exact mk_swap x x t

/-- **The diagonal** `X × ℝP^k → WreathSquare X k`, `(x, [s]) ↦ [x, x, s]`. -/
def diagonal (X : Type) [TopologicalSpace X] (k : ℕ) : C(X × RP k, WreathSquare X k) :=
  (isOpenQuotientMap_prod_projection X k).isQuotientMap.lift _ factorsThrough_diagonal

@[simp] theorem diagonal_projection (x : X) (s : Sphere k) :
    diagonal X k (x, projection k s) = mk (x, x, s) :=
  DFunLike.congr_fun ((isOpenQuotientMap_prod_projection X k).isQuotientMap.lift_comp _
    factorsThrough_diagonal) (x, s)

theorem diagonal_comp_projection :
    (diagonal X k).comp ((ContinuousMap.id X).prodMap (projection k)) =
      mk.comp (Cover.diagonal X k) :=
  ContinuousMap.ext fun p ↦ diagonal_projection p.1 p.2

/-- Two maps on `X × ℝP^k` that agree on the points `(x, [s])` are equal. -/
theorem prod_projective_hom_ext {A : Type*} [TopologicalSpace A] {f g : C(X × RP k, A)}
    (h : ∀ x s, f (x, projection k s) = g (x, projection k s)) : f = g :=
  ContinuousMap.ext fun p ↦ by
    obtain ⟨x, q⟩ := p
    obtain ⟨s, rfl⟩ := exists_projection q
    exact h x s

/-- The diagonal is a map over `ℝP^k`. -/
@[simp] theorem toProjective_diagonal (p : X × RP k) :
    toProjective X k (diagonal X k p) = p.2 := by
  obtain ⟨x, q⟩ := p
  obtain ⟨s, rfl⟩ := exists_projection q
  simp

theorem toProjective_comp_diagonal : (toProjective X k).comp (diagonal X k) = .snd :=
  ContinuousMap.ext toProjective_diagonal

/-- Over the point `[s]` the diagonal is the diagonal of the fibre `X × X`. -/
theorem diagonal_comp_prodMk (s : Sphere k) :
    (diagonal X k).comp ((ContinuousMap.id X).prodMk (.const X (projection k s))) =
      (fibre X s).comp ((ContinuousMap.id X).prodMk (.id X)) :=
  ContinuousMap.ext fun x ↦ diagonal_projection x s

theorem diagonal_injective : Function.Injective (diagonal X k) := by
  rintro ⟨x, p⟩ ⟨y, q⟩ h
  obtain ⟨s, rfl⟩ := exists_projection p
  obtain ⟨t, rfl⟩ := exists_projection q
  rw [diagonal_projection, diagonal_projection] at h
  rcases mk_eq_mk_iff.mp h with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · rfl
  · exact Prod.ext rfl (projection_neg t)

theorem isClosedEmbedding_diagonal [CompactSpace X] [T2Space X] :
    IsClosedEmbedding (diagonal X k) :=
  (diagonal X k).continuous.isClosedEmbedding diagonal_injective

/-! ### Naturality -/

/-- The diagonal is natural in `X` and for odd maps of spheres. -/
theorem mapOdd_comp_diagonal (g : C(X, Y)) (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) :
    (mapOdd g ι hι).comp (diagonal X k) =
      (diagonal Y l).comp (g.prodMap (projectiveMap ι hι)) :=
  prod_projective_hom_ext fun x s ↦ by simp

theorem map_comp_diagonal (g : C(X, Y)) :
    (map g).comp (diagonal X k) = (diagonal Y k).comp (g.prodMap (.id _)) :=
  prod_projective_hom_ext fun x s ↦ by simp

theorem mapSphere_comp_diagonal (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) :
    (mapSphere X ι hι).comp (diagonal X k) =
      (diagonal X l).comp ((ContinuousMap.id X).prodMap (projectiveMap ι hι)) :=
  mapOdd_comp_diagonal _ ι hι

/-- The class `f` of the double cover restricts along the diagonal to the pullback of the generator
of `H¹(ℝP^k; 𝔽₂)`. -/
theorem pull_diagonal_firstClass (X : Type) [TopologicalSpace X] (k : ℕ) :
    pull (diagonal X k) R 1 (firstClass X k) =
      pull (.snd : C(X × RP k, RP k)) R 1 (Geometry.antipodalClass k) := by
  rw [← pull_toProjective, ← pull_comp, toProjective_comp_diagonal]

/-! ### The inclusions induced by the equators -/

/-- The equator inclusion `S^k → S^{k+1}` is an odd map. -/
theorem equator_neg (s : Sphere k) :
    SphereDegree.equator k (-s) = -SphereDegree.equator k s := by
  apply Subtype.ext
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [SphereDegree.equatorVec_apply_last]
  · simp [SphereDegree.equatorVec_apply_castSucc]

/-- The inclusion `WreathSquare X k → WreathSquare X (k + 1)`, `[x, y, s] ↦ [x, y, (s, 0)]`. -/
def inclusion (X : Type) [TopologicalSpace X] (k : ℕ) :
    C(WreathSquare X k, WreathSquare X (k + 1)) :=
  mapSphere X (SphereDegree.equator k) equator_neg

@[simp] theorem inclusion_mk (x y : X) (s : Sphere k) :
    inclusion X k (mk (x, y, s)) = mk (x, y, SphereDegree.equator k s) := mapSphere_mk _ _ x y s

theorem inclusion_comp_diagonal :
    (inclusion X k).comp (diagonal X k) = (diagonal X (k + 1)).comp
      ((ContinuousMap.id X).prodMap (projectiveMap (SphereDegree.equator k) equator_neg)) :=
  mapSphere_comp_diagonal _ _

theorem inclusion_comp_fibre (s : Sphere k) :
    (inclusion X k).comp (fibre X s) = fibre X (SphereDegree.equator k s) :=
  mapSphere_comp_fibre _ equator_neg s

theorem map_comp_inclusion (g : C(X, Y)) :
    (map g).comp (inclusion X k) = (inclusion Y k).comp (map g) :=
  hom_ext fun x y s ↦ by simp

@[simp] theorem pull_inclusion_firstClass :
    pull (inclusion X k) R 1 (firstClass X (k + 1)) = firstClass X k :=
  pull_mapSphere_firstClass _ equator_neg

end TopComb.WreathSquare
