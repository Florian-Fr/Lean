module

public import TopComb.RipsOperations.Detection
public import TopComb.OperationStability.Geometry

/-!
# Gluing metrics and the open Rips filtration

The gluing metric is specified by isometries onto the two sides, the common
basepoint and the distance formula across sides. At a positive scale the Rips
simplices meeting both sides extend to the common vertex. At nonpositive
scales every vertex set is empty.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex
open TopComb.OperationStability TopComb.Persistence
open scoped Classical

universe u

namespace TopComb.RipsOperations

variable {X Y W Z : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace W] [MetricSpace Z]

/-- Nonexpanding vertex maps act on every Rips complex. -/
def Short (f : X → Y) := ∀ a b, dist (f a) (f b) ≤ dist a b

theorem Short.faces {f : X → Y} (hf : Short f) {r s : ℝ} (h : r ≤ s) :
    ∀ σ ∈ strictRips X r, σ.image f ∈ strictRips Y s := by
  intro σ hσ
  refine ⟨hσ.1.image f, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact (hf a b).trans_lt ((hσ.2 a ha b hb).trans_le h)

/-- Rips realization of a nonexpanding map, allowing a simultaneous increase in scale. -/
def lift (f : X → Y) (hf : Short f) {r s : ℝ} (h : r ≤ s) :
    (openRips X).obj r ⟶ (openRips Y).obj s := realizationHom f (hf.faces h)

theorem lift_comp {f : X → Y} {g : Y → Z} {j : X → Z}
    (hf : Short f) (hg : Short g) (hj : Short j) (he : g ∘ f = j)
    {r s t : ℝ} (h : r ≤ s) (h' : s ≤ t) :
    lift f hf h ≫ lift g hg h' = lift j hj (h.trans h') :=
  realizationHom_comp _ _ _ he

theorem short_id : Short (id : X → X) := fun _ _ => le_rfl

theorem short_const (b : Y) : Short (fun _ : X => b) := fun x y => by
  rw [dist_self]
  exact dist_nonneg

theorem lift_id (r : ℝ) :
    lift id (short_id (X := X)) (le_refl r) = 𝟙 ((openRips X).obj r) :=
  realizationHom_id _

/-- A realization of the metric wedge of `(X,x)` and `(Y,y)` in `W`, §3.5.2 of
arXiv:2503.17130. -/
structure Wedge (x : X) (y : Y) (W : Type u) [MetricSpace W] where
  /-- Inclusion of the first summand. -/
  left : X → W
  /-- Inclusion of the second summand. -/
  right : Y → W
  isometry_left : Isometry left
  isometry_right : Isometry right
  base : left x = right y
  cover : ∀ w, w ∈ Set.range left ∨ w ∈ Set.range right
  cross : ∀ a b, dist (left a) (right b) = dist a x + dist b y

namespace Wedge

variable {x : X} {y : Y} (G : Wedge x y W)

/-- Exchange the two sides. -/
def swap : Wedge y x W where
  left := G.right
  right := G.left
  isometry_left := G.isometry_right
  isometry_right := G.isometry_left
  base := G.base.symm
  cover w := (G.cover w).symm
  cross a b := by rw [dist_comm, G.cross, add_comm]

theorem short_left : Short G.left := fun _ _ => (G.isometry_left.dist_eq _ _).le

theorem short_right : Short G.right := G.swap.short_left

/-- Collapse the other side to the basepoint. -/
def project (w : W) : X := if h : w ∈ Set.range G.left then h.choose else x

theorem project_left (a : X) : G.project (G.left a) = a := by
  have ha : G.left a ∈ Set.range G.left := ⟨a, rfl⟩
  rw [project, dite_eq_left ha]
  exact G.isometry_left.injective ha.choose_spec

theorem project_right (b : Y) : G.project (G.right b) = x := by
  rw [project]
  split
  next h =>
    have he := G.cross h.choose b
    rw [h.choose_spec, dist_self] at he
    exact dist_eq_zero.mp (le_antisymm
      ((le_add_of_nonneg_right dist_nonneg).trans_eq he.symm) dist_nonneg)
  next => rfl

theorem short_project : Short G.project := by
  intro a b
  rcases G.cover a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases G.cover b with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [G.project_left, G.project_left, G.isometry_left.dist_eq]
  · rw [G.project_left, G.project_right, G.cross]
    exact le_add_of_nonneg_right dist_nonneg
  · rw [G.project_right, G.project_left, dist_comm, dist_comm (G.right _), G.cross]
    exact le_add_of_nonneg_right dist_nonneg
  · rw [G.project_right, G.project_right, dist_self]
    exact dist_nonneg

/-- The collapse as a self-map. -/
def fold := G.left ∘ G.project

theorem short_fold : Short G.fold :=
  fun a b => (G.short_left _ _).trans (G.short_project a b)

/-- Ambient vertices lying on the first side. -/
def side (r : ℝ) : Set (vertexSet (strictRips W r)) := {a | a.val ∈ Set.range G.left}

theorem mixed {r : ℝ} (p : vertexSet (strictRips W r)) (hp : p.val = G.left x) :
    Mixed (onVertices (strictRips W r)) (G.side r) (G.swap.side r) p := by
  let : DecidableEq (vertexSet (strictRips W r)) := fun _ _ => Classical.propDecidable _
  rintro s hs ⟨a, ha, a', ea⟩ ⟨b, hb, b', eb⟩
  change G.right b' = b.val at eb
  have ht := mem_onVertices.mp hs
  have hl (v w) (hv : v ∈ s) (hw : w ∈ s) : dist v.val w.val < r :=
    ht.2 _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hw)
  have hd (v) (hv : v ∈ s) : dist v.val p.val < r := by
    rcases G.cover v.val with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hh := hl v b hv hb
      rw [← hu, ← eb, G.cross] at hh
      rw [← hu, hp, G.isometry_left.dist_eq]
      exact (le_add_of_nonneg_right dist_nonneg).trans_lt hh
    · have hh := hl a v ha hv
      rw [← hu, ← ea, G.cross] at hh
      rw [← hu, hp, G.base, G.isometry_right.dist_eq]
      exact (le_add_of_nonneg_left dist_nonneg).trans_lt hh
  apply mem_onVertices.mpr
  refine ⟨(Finset.insert_nonempty _ _).image _, ?_⟩
  intro u hu v hv
  obtain ⟨c, hc, eu⟩ := Finset.mem_image.mp hu
  obtain ⟨e, he, ev⟩ := Finset.mem_image.mp hv
  subst u v
  rcases Finset.mem_insert.mp hc with rfl | hc' <;>
    rcases Finset.mem_insert.mp he with rfl | he'
  · rw [dist_self]
    exact dist_nonneg.trans_lt (hl a a ha ha)
  · rw [dist_comm]
    exact hd _ he'
  · exact hd _ hc'
  · exact hl _ _ hc' he'

theorem fold_fixed {r : ℝ} (z : (onVertices (strictRips W r)).Realization)
    (hz : (z.val.support : Set _) ⊆ G.side r) :
    lift G.fold G.short_fold (le_refl r) z = z := by
  apply Subtype.ext
  change ((onVerticesMap G.fold (G.short_fold.faces (le_refl r))).realizationMap z).val = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  refine (Finsupp.mapDomain_congr (g := id) ?_).trans Finsupp.mapDomain_id
  intro i hi
  obtain ⟨u, hu⟩ := hz hi
  apply Subtype.ext
  change G.left (G.project i.val) = i.val
  rw [← hu, G.project_left]

/-- Restriction to both sides detects cohomology classes at every scale. -/
theorem joint (k : Type u) [Field k] (n : ℕ) (r : ℝ)
    {u v : H k n ((openRips W).obj r)}
    (hl : pull k n (lift G.left G.short_left (le_refl r)) u =
      pull k n (lift G.left G.short_left (le_refl r)) v)
    (hr : pull k n (lift G.right G.short_right (le_refl r)) u =
      pull k n (lift G.right G.short_right (le_refl r)) v) : u = v := by
  by_cases h : 0 < r
  · let p : vertexSet (strictRips W r) :=
      ⟨G.left x, Finset.singleton_nonempty _, by simp [h]⟩
    have he (G : Wedge x y W) :
        lift G.fold G.short_fold (le_refl r) =
          lift G.project G.short_project (le_refl r) ≫ lift G.left G.short_left (le_refl r) :=
      (lift_comp _ _ _ rfl _ _).symm
    refine detect k (A := G.side r) (B := G.swap.side r)
      (p := p) ⟨x, rfl⟩ ⟨y, G.base.symm⟩ (G.mixed p rfl) (fun a => G.cover a.val)
      (G.fold_fixed (r := r)) (G.swap.fold_fixed (r := r)) n ?_ ?_
    · rw [he]
      unfold pull
      erw [TopCat.singularCohomologyMap_comp]
      exact congrArg (pull k n (lift G.project G.short_project (le_refl r))) hl
    · rw [show lift G.swap.fold G.swap.short_fold (le_refl r) =
            lift G.swap.project G.swap.short_project (le_refl r) ≫
              lift G.right G.short_right (le_refl r) from (lift_comp _ _ _ rfl _ _).symm]
      unfold pull
      erw [TopCat.singularCohomologyMap_comp]
      exact congrArg (pull k n (lift G.swap.project G.swap.short_project (le_refl r))) hr
  · have he : IsEmpty ((openRips W).obj r) := by
      constructor
      intro z
      have hz := mem_onVertices.mp (support_mem (onVertices (strictRips W r)) z)
      obtain ⟨a, ha⟩ := hz.1
      exact h (dist_nonneg.trans_lt (hz.2 a ha a ha))
    have hf : lift G.project G.short_project (le_refl r) ≫ lift G.left G.short_left (le_refl r) =
        𝟙 ((openRips W).obj r) := by ext z; exact isEmptyElim z
    have e : pull k n (lift G.left G.short_left (le_refl r)) ≫
        pull k n (lift G.project G.short_project (le_refl r)) = 𝟙 _ := by
      unfold pull
      rw [← TopCat.singularCohomologyMap_comp, hf, TopCat.singularCohomologyMap_id]
    have := congrArg (pull k n (lift G.project G.short_project (le_refl r))) hl
    exact (ConcreteCategory.congr_hom e u).symm.trans (this.trans (ConcreteCategory.congr_hom e v))

end Wedge

end TopComb.RipsOperations
